{-# LANGUAGE OverloadedStrings #-}
{-# OPTIONS_GHC -Wall #-}

-- | Core expressions as JavaScript (@docs/m1a-js-on-core.md@ §J15).
--
-- This is @Generate.JavaScript.Expression@ written against 'Core.AST' instead of
-- @AST.Optimized@, and most of it is a translation with nothing to decide: the
-- calling convention, the currying helpers, the constructor representation and
-- the operator table are the JS backend's and are unchanged, because a program
-- has to answer the same.
--
-- __Three places it is not a translation__, and they are why dropping the @Opt@
-- hop was worth doing rather than only tidy:
--
--   * __A join point is a jump__ (C15). @Opt@ has no general labelled block —
--     @Opt.Jump@ existed only inside a decider — so @Generate.FromCore@ compiled
--     a 'Core.AST.EJoin' to a function and an 'Core.AST.EJump' to a call, which
--     costs a closure. Here a join is a labelled loop and a jump is a @break@ or
--     a @continue@; see 'joins'.
--   * __A pattern is compiled here__, from 'Core.AST.ECase', rather than by
--     `Optimize.DecisionTree` before it. Alternatives are tested in source order
--     and no branch body is duplicated, which is the same naive matcher §J8
--     describes and the same reason: decision trees are C4's optional Core→Core
--     pass, and "Core.Pass.Case" is where they live.
--   * __A literal is written, not pasted__ (§J4). C2 keeps Core's text as
--     characters, so "Generate.JavaScript.Literal" writes the JavaScript.
module Generate.CoreJS.Expression
  ( Env (..),
    Ctor (..),
    Shape (..),
    Code (..),
    codeToExpr,
    codeToStmtList,
    generate,
    generateField,
    ctorArity,
    ctorDefinition,
    isBool,
    dictHelpers,
  )
where

import Core.AST qualified as Core
import Core.Prim qualified as CorePrim
import Control.Monad.Trans.State.Strict (runState, state)
import Core.Pass.Specialize qualified as Specialize
import Core.Refs qualified as Refs
import Data.ByteString.Builder qualified as B
import Data.Index qualified as Index
import Data.IntMap qualified as IntMap
import Data.List qualified as List
import Data.Map (Map, (!))
import Data.Map qualified as Map
import Data.Name (Name)
import Data.Name qualified as Name
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Utf8 qualified as Utf8
import Generate.CoreJS.Prim qualified as Prim
import Generate.JavaScript.Builder qualified as JS
import Generate.JavaScript.Literal qualified as Literal
import Generate.JavaScript.Name qualified as JsName
import Generate.Mode qualified as Mode
import Gren.ModuleName qualified as ModuleName
import Gren.Package qualified as Pkg
import Reporting.Annotation qualified as A
import Data.Monoid (All (..))

-- ENVIRONMENT

-- | What generating one expression needs to know beyond the expression.
data Env = Env
  { _mode :: Mode.Mode,
    -- | Every reachable constructor, by name. A constructor's /shape/ is not on
    -- the `Core.AST.ECtor` node — the node carries a tag, and whether that tag
    -- is a JavaScript integer, a field of a record or nothing at all depends on
    -- the whole datatype (C9: the representation is backend-local).
    _ctors :: Map Core.QualName Ctor,
    -- | The arity of every top-level binding that is a function, so that a
    -- saturated call can go straight to the uncurried @name$@ rather than
    -- through @A2@. `Generate.JavaScript.makeArgLookup` reads the same thing off
    -- the graph.
    _arities :: Map Core.QualName Int,
    -- | Every top-level binding whose whole body is one primitive applied to
    -- its own parameters, and which primitive that is.
    --
    -- A @\@prim@ declaration lowers to exactly that shape (C13, D143), so this
    -- is the set of them plus anything that happens to be written the same way.
    -- A /saturated/ call to one is the primitive at the call site's arguments,
    -- which is why @Bitwise.and a b@ is @a & b@ and @x + 1@ at an `Int` is
    -- @(x + 1) | 0@ rather than two calls to reach the same operator. The
    -- rewrite is 'call''s and 'Generate.CoreJS.Prim.inlines' says which
    -- primitives are eligible.
    _prims :: Map Core.QualName CorePrim.PrimOp,
    -- | The joins in scope, and how to enter each one. See 'joins'.
    _tails :: Map Name Join,
    -- | The module being generated, which is what the source map records as the
    -- origin of every position in it.
    _home :: ModuleName.Canonical,
    -- | How many @case@ scrutinees are already bound to a temporary above this
    -- point, which is what names the next one.
    --
    -- A JavaScript @var@ is function-scoped, so two @case@ expressions in one
    -- function must not name their scrutinee the same way unless one is finished
    -- with it before the other starts. Nesting is the only way they overlap —
    -- siblings in a chain each assign before they read — so the nesting depth is
    -- a sufficient and deterministic name. The old pipeline gets the same thing
    -- from @Optimize.Names@' @_v0@ counter.
    _depth :: Int,
    -- | The makers in scope (D580, 'lifted'): a call to one is a plain
    -- JavaScript call, since a maker is a plain function of its arguments.
    _makers :: Set Name
  }

-- | What a constructor compiles to, which the datatype decides and not the
-- constructor: one constructor with one field is unboxed, all-nullary
-- constructors are an enum, anything else is a tagged record.
data Ctor = Ctor
  { _ctorShape :: !Shape,
    _ctorTag :: !Int,
    -- | How many arguments this constructor takes.
    _ctorFields :: !Int,
    -- | How many constructors the datatype has. A one-constructor type is
    -- irrefutable and gets no test at all, which is what keeps a record-shaped
    -- @type@ from being compared against itself.
    _ctorAlts :: !Int,
    _ctorHome :: !ModuleName.Canonical,
    _ctorShort :: !Name,
    -- | The record's field names, alphabetical, when this is a flat
    -- constructor (D485): one of several whose one field is a closed record,
    -- built as @{ $: tag, f1: …, fn: … }@ rather than as @{ $: tag, a: { … } }@.
    _ctorFlat :: !(Maybe [Name])
  }

data Shape = Normal | Enum | Unbox
  deriving (Eq)

-- | Where an 'Core.AST.EJump' goes.
--
-- @_joinLabel@ is the JavaScript label; @_joinParams@ are the variables a jump
-- assigns before transferring. 'JumpBreak' leaves the block the join's body
-- follows, 'JumpContinue' goes back to the top of the join's own body.
data Join = Join
  { _joinLabel :: !JsName.Name,
    _joinParams :: ![Name],
    _joinKind :: !JumpKind
  }

data JumpKind = JumpBreak | JumpContinue

-- CODE CHUNKS

-- | An expression, or the statements that produce one. The same distinction
-- `Generate.JavaScript.Expression` makes, and for the same reason: a @let@ and a
-- @case@ are statements in JavaScript, and wrapping every one of them in an
-- immediately-invoked function would be both slower and unreadable.
data Code
  = JsExpr JS.Expr
  | JsBlock [JS.Stmt]

codeToExpr :: Code -> JS.Expr
codeToExpr code =
  case code of
    JsExpr expr -> expr
    JsBlock stmts
      | Just expr <- conditional stmts -> expr
      | otherwise -> JS.Call (JS.Function Nothing [] stmts) []

-- | A block that is only @if@s and @return@s, as the conditional expression it
-- is (D483, geng-lang @pre-m3-js.md@ §JS2). Since D442 a @case@ an inlined
-- body leaves in expression position is common — @p1 || p2@ inlined from
-- @Basics.or@ is @if (p1) { return true; } else { return p2; }@ — and a
-- function made and called for it on every evaluation cost the formatter's
-- parser a tenth of its time. Anything with a binding in it stays a function:
-- a @var@ in an expression would be the enclosing function's, and sibling
-- blocks may bind one name.
conditional :: [JS.Stmt] -> Maybe JS.Expr
conditional stmts =
  case stmts of
    [JS.Return expr] -> Just expr
    [JS.Block inner] -> conditional inner
    [JS.IfStmt cond yes no] -> JS.If cond <$> arm yes <*> arm no
    JS.IfStmt cond yes JS.EmptyStmt : rest@(_ : _) -> JS.If cond <$> arm yes <*> conditional rest
    _ -> Nothing
  where
    arm stmt =
      case stmt of
        JS.Block inner -> conditional inner
        _ -> conditional [stmt]

codeToStmtList :: Code -> [JS.Stmt]
codeToStmtList code =
  case code of
    JsExpr (JS.Call (JS.Function Nothing [] stmts) []) -> stmts
    JsExpr expr -> [JS.Return expr]
    JsBlock stmts -> stmts

-- EXPRESSIONS

jsExpr :: Env -> Core.Expr -> JS.Expr
jsExpr env = codeToExpr . generate env

generate :: Env -> Core.Expr -> Code
generate env whole@(Core.Expr value tipe sp) =
  let pos = start sp
   in case value of
        _
          | Just (a, b) <- stringAppend env whole ->
              JsExpr (appendChain env a b)
        Core.EVar name ->
          JsExpr (JS.TrackedRef (_home env) pos (JsName.fromLocalHumanReadable name) (JsName.fromLocal name))
        Core.EGlobal q
          | isInboundCheck q ->
              JsExpr (inboundCheck env pos (inboundHoles tipe))
          | isMigrateCheck q ->
              JsExpr (checkRef env pos q (inboundHoles tipe))
          | isOutboundOut q ->
              JsExpr (outboundOut env pos (outboundHoles tipe))
          | otherwise ->
              JsExpr (globalRef env pos q)
        Core.ELit lit ->
          JsExpr (literal env pos lit)
        Core.ELam binders body ->
          function env pos (map Core._binderName binders) (generate env body)
        Core.EApp fn args ->
          JsExpr (call env pos fn args)
        Core.ELet binds body ->
          JsBlock (map (localBind env) binds ++ codeToStmtList (generate env body))
        Core.ELetRec binds body ->
          -- A `var` is hoisted and a function body does not run until it is
          -- called, so a recursive group needs no more than the same statements:
          -- Canonical rejects value cycles, which is the argument §J8 makes for
          -- the same shortcut at the top level.
          JsBlock (map (localBind env) binds ++ codeToStmtList (generate env body))
        Core.EJoin binds body ->
          JsBlock (joins env binds body)
        Core.EJump join args ->
          JsBlock (jump env join args)
        Core.ECase scrutinee alts fallback ->
          JsBlock (caseOf env scrutinee alts fallback)
        Core.ECtor name tag args ->
          JsExpr (ctor env pos name tag args)
        Core.ERecord fields ->
          JsExpr (record env sp fields)
        -- An update is `{ ...base, f: v }`, where it was a call of a helper,
        -- `_Record_update`, emitted in every program (D288): the helper
        -- copied with `for … in`, key by key, at one site that saw every
        -- record's shape, and V8 kept a copy past 19 fields as a dictionary
        -- (geng-lang `open-items.md`). One `Core.Pass.InPlace` marked is
        -- `_Record_assign`, which writes the fields into the base.
        Core.EUpdate base fields w ->
          JsExpr $
            if w == Core.InPlace
              then JS.Call (JS.Ref (JsName.fromLocalHumanReadable "_Record_assign")) [jsExpr env base, record env sp fields]
              else
                JS.TrackedUpdate
                  (_home env)
                  (region sp)
                  (jsExpr env base)
                  [ (A.At (region sp) (generateField (_mode env) name), jsExpr env fieldValue)
                  | (name, fieldValue) <- fields
                  ]
        Core.EAccess base name ->
          JsExpr (JS.TrackedAccess (jsExpr env base) (_home env) pos (generateField (_mode env) name))
        Core.EArray items ->
          JsExpr (JS.TrackedArray (_home env) (region sp) (map (jsExpr env) items))
        Core.EPrim op args ->
          JsExpr (Prim.prim op (map (jsExpr env) args))
        Core.ECrash (Core.Todo place message) ->
          -- D335: `_Crash_todo` throws stock's `Error`, so a `Debug.todo`
          -- stops the program the way any uncaught crash does (D257).
          JsExpr $
            JS.Call
              (JS.Ref (JsName.fromLocalHumanReadable "_Crash_todo"))
              [JS.String (text_ (Utf8.toChars place)), jsExpr env message]
        Core.ECrash _ ->
          error "Generate.CoreJS: ECrash — only Debug.todo's is produced (docs/m1a-lowering.md §L4)"
        Core.ETyLam _ _ ->
          error "Generate.CoreJS: ETyLam — specialization is M1b (docs/m1a-lowering.md §L2)"
        Core.ETyApp _ _ ->
          error "Generate.CoreJS: ETyApp — specialization is M1b (docs/m1a-lowering.md §L2)"
        Core.EWitLam binders body ->
          -- R1 says witness passing exists in every backend as the semantics.
          -- Here it costs nothing to have: a witness is a record (§G26), so
          -- abstracting over one is a function and applying one is a call, and
          -- the only reason these are separate nodes is that specialization
          -- erases exactly them and nothing else.
          function env pos (map Core._binderName binders) (generate env body)
        Core.EWitApp fn args ->
          JsExpr (call env pos fn args)

-- | A reference to a top-level name.
--
-- A kernel function is spelled the way `Gren.Kernel` splices it; a @Debug@ value
-- goes to the @Debug@ module the frontend routes it through. Neither is ever a
-- constructor: a constructor reaches the generator as `Core.AST.ECtor`, and a
-- bare one is an @ELam@ around a saturated application of it.
globalRef :: Env -> A.Position -> Core.QualName -> JS.Expr
globalRef env pos (Core.QualName home@(ModuleName.Canonical pkg raw) name)
  | pkg == Pkg.kernel = JS.Ref (JsName.fromKernel raw name)
  | otherwise =
      JS.TrackedRef (_home env) pos (JsName.fromGlobalHumanReadable home name) (JsName.fromGlobal home name)

localBind :: Env -> Core.Bind -> JS.Stmt
localBind env (Core.Bind binder body) =
  let name = Core._binderName binder
      var = JS.TrackedVar (_home env) (start (Core._binderSpan binder)) (JsName.fromLocalHumanReadable name) (JsName.fromLocal name)
   in case generate env body of
        JsBlock stmts
          | Nothing <- conditional stmts,
            hoistable body ->
              -- D793 (geng-lang @m3-js-inline.md@, @pre-m3-js.md@ §JS2's
              -- second way): the block as statements of the enclosing
              -- function, each @return e@ the @var@ again and a break out of a
              -- labelled block, where it was a function made and called on the
              -- spot. A @var@ may be declared again, and the block's own are
              -- names no other statement of the function binds.
              let label = JsName.makeLabel name 9
               in JS.LabelledBlock label (map (assignReturns (\e -> JS.Block [var e, JS.Break (Just label)])) stmts)
        code -> var (codeToExpr code)

-- | A block that may be statements of the function around it (D793): it
-- makes no function, so no closure can capture a variable the enclosing
-- function shares between iterations, and every name it binds is one the
-- passes made (@$m@, @$n@), from counters that restart at each definition, so
-- it rebinds nothing around it. A name someone wrote is not taken: nothing
-- promises it is bound once in a definition (a specialized witness method
-- keeps its names, D780), and that is registered (D796).
hoistable :: Core.Expr -> Bool
hoistable e =
  ok (Core._exprValue e) && getAll (Specialize.children_ (All . hoistable) e)
  where
    ok v =
      case v of
        Core.ELam _ _ -> False
        Core.ELetRec _ _ -> False
        Core.ETyLam _ _ -> False
        Core.EWitLam _ _ -> False
        Core.ELet binds _ -> all (made . Core._binderName . Core._bindBinder) binds
        Core.ECase _ alts _ -> all (all made . Set.toList . Refs.patternBinders . Core._altPattern) alts
        Core.EJoin _ _ -> False
        _ -> True
    made n = take 1 (Name.toChars n) == "$"

-- | Every @return@ of a block, not inside a function, replaced.
assignReturns :: (JS.Expr -> JS.Stmt) -> JS.Stmt -> JS.Stmt
assignReturns f stmt =
  case stmt of
    JS.Return e -> f e
    JS.Block ss -> JS.Block (map (assignReturns f) ss)
    JS.IfStmt c a b -> JS.IfStmt c (assignReturns f a) (assignReturns f b)
    JS.Labelled l s' -> JS.Labelled l (assignReturns f s')
    JS.LabelledBlock l ss -> JS.LabelledBlock l (map (assignReturns f) ss)
    JS.While c s' -> JS.While c (assignReturns f s')
    JS.Switch c cases -> JS.Switch c [case k of JS.Case x ss -> JS.Case x (map (assignReturns f) ss); JS.Default ss -> JS.Default (map (assignReturns f) ss) | k <- cases]
    other -> other

-- LITERALS

literal :: Env -> A.Position -> Core.Literal -> JS.Expr
literal env pos lit =
  case lit of
    Core.LInt n -> JS.TrackedInt (_home env) pos (fromIntegral n)
    -- A 64-bit literal is a BigInt literal, which is the digits with an `n`
    -- after them -- the representation `Generate.CoreJS.Prim` gives both 64-bit
    -- types. `JS.TrackedFloat` is the node that carries a numeric token
    -- verbatim; there is no `TrackedBigInt`, and adding one would buy a name
    -- and nothing else, since every consumer treats the two the same way
    -- (nothing looks).
    Core.LInt64 n -> JS.TrackedFloat (_home env) pos (B.string7 (show n ++ "n"))
    Core.LUInt64 n -> JS.TrackedFloat (_home env) pos (B.string7 (show n ++ "n"))
    -- A `BigInt` is JavaScript's own (Dgmk30), its literal the same form.
    Core.LBigInt n -> JS.TrackedFloat (_home env) pos (B.string7 (show n ++ "n"))
    -- A `UInt32` is an ordinary JavaScript number in `[0, 2^32)`.
    Core.LUInt32 n -> JS.TrackedInt (_home env) pos (fromIntegral n)
    Core.LFloat d -> JS.TrackedFloat (_home env) pos (Utf8.toBuilder (Literal.float d))
    Core.LFloat32 f -> JS.TrackedFloat (_home env) pos (Utf8.toBuilder (Literal.float (realToFrac f)))
    Core.LString text -> JS.TrackedString (_home env) pos (text_ (Utf8.toChars text))
    -- A `Char` is its code point (C8, `docs/m1b-str.md` §T12), which on
    -- JavaScript is an ordinary number in `[0, 0x10FFFF]` -- the same
    -- representation the M1a C spike's `Generate.LowC` emitted for one, and the C
    -- backend's `Geng.C.Low` does.
    --
    -- It was a one-character string, and in dev mode that string boxed in a
    -- `String` object by the kernel's `_Utils_chr`, so that the untyped printer
    -- could tell a `Char` from a `String`. Three other places in this module
    -- knew about the box; none of them is here any more, and dev and release
    -- now write the same thing.
    Core.LChar code -> JS.TrackedInt (_home env) pos (fromIntegral code)

text_ :: [Char] -> B.Builder
text_ = Utf8.toBuilder . Literal.string

-- RECORDS

record :: Env -> Core.Span -> [(Core.Field, Core.Expr)] -> JS.Expr
record env sp fields =
  JS.TrackedObject
    (_home env)
    (region sp)
    [ (A.At (region sp) (generateField (_mode env) name), jsExpr env value)
    | (name, value) <- fields
    ]

generateField :: Mode.Mode -> Name -> JsName.Name
generateField mode name =
  case mode of
    Mode.Dev -> JsName.fromLocal name
    Mode.Prod fields -> fields ! name

-- CONSTRUCTORS

-- | A saturated constructor application, which is the only shape Core has:
-- `Core.Lower.Expression` eta-expands a constructor used as a value, so a bare
-- one is an @ELam@ around one of these.
--
-- __A constructor with arguments is built inline__ rather than called, which the
-- old pipeline could not do: it reached a constructor through @Opt.VarGlobal@
-- and so had to call the function it emitted. Saturation is on the Core node, so the
-- record can be written where it is used.
--
-- __A nullary one is a reference__ to the @var@ 'ctorDefinition' emits, so that
-- @Nothing@ is one object in dev mode rather than one per mention.
-- The tag is not read: 'lookupCtor' already has it, from the env's ctor table,
-- and taking the caller's would be a second source for one fact.
ctor :: Env -> A.Position -> Core.QualName -> Int -> [Core.Expr] -> JS.Expr
ctor env pos name@(Core.QualName _ short) _tag args
  | isBool name = JS.TrackedBool (_home env) pos (short == Name.true)
  | otherwise =
      let c = lookupCtor env name
          built = map (jsExpr env) args
       in case (_ctorShape c, _ctorFlat c, args) of
            (Enum, _, _) -> ctorRef c
            (_, _, []) -> ctorRef c
            (Unbox, _, [_]) | Mode.Prod _ <- _mode env, [one] <- built -> one
            (_, Just _, [Core.Expr (Core.ERecord fields) _ _]) ->
              JS.Object ((JsName.dollar, tagValue env c) : [(generateField (_mode env) f, jsExpr env v) | (f, v) <- fields])
            (_, Just names, [_]) ->
              JS.Call (flatFrom env c names) built
            _ -> object env c built

ctorRef :: Ctor -> JS.Expr
ctorRef c = JS.Ref (JsName.fromGlobal (_ctorHome c) (_ctorShort c))

-- | A flat constructor of a record that is not written out where it is built
-- (a variable, a call): a function of the record copying its fields beside
-- the tag. The record a flat constructor is built of is almost always written
-- out in place, which 'ctor' builds directly.
flatFrom :: Env -> Ctor -> [Name] -> JS.Expr
flatFrom env c names =
  let r = JsName.fromLocal (Name.fromChars "record")
   in JS.Function Nothing [r] [JS.Return (flatObject env c (JS.Ref r) names)]

flatObject :: Env -> Ctor -> JS.Expr -> [Name] -> JS.Expr
flatObject env c r names =
  JS.Object ((JsName.dollar, tagValue env c) : [(field, JS.Access r field) | f <- names, let field = generateField (_mode env) f])

-- | A flat constructor's record, built back from the constructor: for a
-- pattern that binds the record as a whole, which is the one place a program
-- takes it as a value of its own.
flatRecord :: Env -> JS.Expr -> [Name] -> JS.Expr
flatRecord env value names =
  JS.Object [(field, JS.Access value field) | f <- names, let field = generateField (_mode env) f]

-- | The tagged record a constructor builds: the tag under @$@, then one field
-- per argument named @a@, @b@, … in order.
object :: Env -> Ctor -> [JS.Expr] -> JS.Expr
object env c built =
  JS.Object $
    (JsName.dollar, tagValue env c)
      : Index.indexedMap (\i value -> (JsName.fromIndex i, value)) built

tagValue :: Env -> Ctor -> JS.Expr
tagValue env c =
  case _mode env of
    Mode.Dev -> JS.String (Name.toBuilder (_ctorShort c))
    Mode.Prod _ -> JS.Int (tagToInt c)

-- | A nullary constructor of an all-nullary datatype: the tag itself under
-- @--optimize@, and the one-field record in dev so that `Debug.toString` can
-- still print a name.
enumValue :: Env -> Ctor -> JS.Expr
enumValue env c =
  case _mode env of
    Mode.Dev -> JS.Object [(JsName.dollar, JS.String (Name.toBuilder (_ctorShort c)))]
    Mode.Prod _ -> JS.Int (tagToInt c)

-- | A constructor's tag under @--optimize@: its number. Stock Gren numbered
-- `Dict`'s two from the other end, for kernel JavaScript's @Debug.toString@,
-- which Geng does not have (D16); the rule, whose precedence also caught any
-- constructor named @RBEmpty_gren_builtin@, is gone (review-2026-11-21 P10).
tagToInt :: Ctor -> Int
tagToInt =
  _ctorTag

-- | The @var@ a constructor needs.
--
-- Core itself needs none: every 'Core.AST.ECtor' is saturated and is built where
-- it stands. __Kernel JavaScript__ is what needs them, and it is not a corner
-- case — @_Utils_compare@ returns @__Basics_LT@, @__Basics_EQ@ or @__Basics_GT@,
-- so the three constructors of @Order@ are read by the function every @compare@
-- in every program goes through. @Maybe.Just@ and @Result.Ok@ are two more of
-- §J7's eighteen. So one is emitted for every constructor, as the old pipeline
-- does, and 'ctor' uses it for the nullary case where sharing is worth more than
-- inlining.
--
-- @True@ and @False@ are the exception: both paths compile them to JavaScript
-- literals, and no kernel file names either.
--
-- __The unboxed case differs from the old pipeline on purpose.__ @Opt.Box@ under
-- @--optimize@ is a reference to @Basics.identity@, which makes a constructor
-- depend on a /binding/ and so gives it a place in the link order. Writing the
-- function out instead costs a few bytes once and means a constructor depends on
-- nothing at all, which is what lets 'Generate.CoreJS' emit them ahead of
-- everything else without a fourth kind of thing in the order.
ctorDefinition :: Env -> Core.QualName -> Maybe JS.Stmt
ctorDefinition env name
  | isBool name = Nothing
  | otherwise =
      let c = lookupCtor env name
          arity = _ctorFields c
          argNames = Index.indexedMap (\i _ -> JsName.fromIndex i) [1 .. arity]
          global = JsName.fromGlobal (_ctorHome c) (_ctorShort c)
          direct = JsName.fromGlobalDirectFn (_ctorHome c) (_ctorShort c)
          body = JS.Object ((JsName.dollar, tagValue env c) : map (\n -> (n, JS.Ref n)) argNames)
       in case (_ctorShape c, arity) of
            (Enum, _) -> Just (JS.Var global (enumValue env c))
            (_, 0) -> Just (JS.Var global body)
            (Unbox, _) ->
              -- `function ($) { return $; }` in `--optimize`, and the tagged
              -- record in dev, where the tag is what `Debug.toString` prints.
              Just $
                JS.Var global $
                  case _mode env of
                    Mode.Prod _ -> JS.Function Nothing [JsName.dollar] [JS.Return (JS.Ref JsName.dollar)]
                    Mode.Dev -> JS.Function Nothing argNames [JS.Return body]
            (Normal, 1)
              | Just names <- _ctorFlat c ->
                  Just (JS.Var global (flatFrom env c names))
              | otherwise ->
                  Just (JS.Var global (JS.Function Nothing argNames [JS.Return body]))
            (Normal, _) ->
              Just $
                JS.Block
                  [ JS.Var direct (JS.Function Nothing argNames [JS.Return body]),
                    JS.Var global (codeToExpr (curriedRef argNames direct))
                  ]

-- | How many arguments a constructor takes, so that a saturated application of
-- one can be called directly.
ctorArity :: Env -> Core.QualName -> Maybe Int
ctorArity env name =
  case Map.lookup name (_ctors env) of
    Just c | _ctorShape c == Normal -> Just (_ctorFields c)
    _ -> Nothing

-- | D582's four @Dict@ transient primitives (geng-lang @m3-fold.md@ §FL10),
-- written with this program's spelling of a @Dict@ node: its tag and its
-- fields, which @--optimize@ renames. The owner is a property @$o@ that only a
-- transient's nodes carry (D576), which no renamed field can be, since a
-- renamed field is letters; a persistent node has none, so it is never the
-- running loop's. Owners count from 1 and never come back: a double counts
-- to 2^53 before one would.
--
-- > _Dict_edit(o, n, c, l, r): n written, if it carries o; n, if nothing
-- >   changes; otherwise a node carrying o with n's key and value.
dictHelpers :: Env -> [JS.Stmt]
dictHelpers env =
  let c = lookupCtor env (Core.QualName ModuleName.dict (Name.fromChars "RBNode_gren_builtin"))
      field = generateField (_mode env) . Name.fromChars
      color = field "color"
      key = field "key"
      left = field "left"
      right = field "right"
      value = field "value"
      owner = JsName.fromLocalHumanReadable (Name.fromChars "$o")
      ref = JS.Ref . JsName.fromLocalHumanReadable . Name.fromChars
      local = JsName.fromLocalHumanReadable . Name.fromChars
      o = ref "o"
      n = ref "n"
      cv = ref "c"
      k = ref "k"
      v = ref "v"
      l = ref "l"
      r = ref "r"
      at e f = JS.Access e f
      set e f x = JS.ExprStmt (JS.Assign (JS.LDot e f) x)
      setIfMoved e f x = JS.IfStmt (JS.Infix JS.OpNe (at e f) x) (set e f x) JS.EmptyStmt
      owned = JS.Infix JS.OpEq (at n owner) o
      node args = JS.Call (ref "_Dict_node") args
      counter = local "_Dict_owners"
   in [ JS.Var counter (JS.Int 0),
        JS.FunctionStmt
          (local "_Dict_owner")
          []
          [JS.Return (JS.Assign (JS.LRef counter) (JS.Infix JS.OpAdd (JS.Ref counter) (JS.Int 1)))],
        JS.FunctionStmt
          (local "_Dict_node")
          (map local ["o", "c", "k", "v", "l", "r"])
          [JS.Return (JS.Object [(JsName.dollar, tagValue env c), (color, cv), (key, k), (left, l), (right, r), (value, v), (owner, o)])],
        JS.FunctionStmt
          (local "_Dict_edit")
          (map local ["o", "n", "c", "l", "r"])
          [ JS.IfStmt
              owned
              (JS.Block [set n color cv, setIfMoved n left l, setIfMoved n right r, JS.Return n])
              JS.EmptyStmt,
            JS.IfStmt
              (JS.Infix JS.OpAnd (JS.Infix JS.OpEq (at n color) cv) (JS.Infix JS.OpAnd (JS.Infix JS.OpEq (at n left) l) (JS.Infix JS.OpEq (at n right) r)))
              (JS.Return n)
              JS.EmptyStmt,
            JS.Return (node [o, cv, at n key, at n value, l, r])
          ],
        JS.FunctionStmt
          (local "_Dict_editValue")
          (map local ["o", "n", "v"])
          [ JS.IfStmt owned (JS.Block [set n value v, JS.Return n]) JS.EmptyStmt,
            JS.Return (node [o, at n color, at n key, v, at n left, at n right])
          ]
      ]

lookupCtor :: Env -> Core.QualName -> Ctor
lookupCtor env name@(Core.QualName _ short) =
  case Map.lookup name (_ctors env) of
    Just c -> c
    Nothing -> error ("Generate.CoreJS: no datatype declares " ++ Name.toChars short)

isBool :: Core.QualName -> Bool
isBool (Core.QualName home short) =
  home == ModuleName.basics && (short == Name.true || short == Name.false)

-- FUNCTIONS

-- | A curried function: the uncurried body wrapped in @F2@ … @F9@.
function :: Env -> A.Position -> [Name] -> Code -> Code
function env pos params body =
  let args = [A.At (A.Region pos pos) (JsName.fromLocal p) | p <- params]
   in case IntMap.lookup (length params) funcHelpers of
        Just helper ->
          JsExpr (JS.Call helper [JS.TrackedFunction (_home env) pos args (codeToStmtList body)])
        Nothing ->
          case args of
            [_] -> JsExpr (JS.TrackedFunction (_home env) pos args (codeToStmtList body))
            _ -> foldr addArg body (map A.toValue args)
  where
    addArg arg code = JsExpr (JS.Function Nothing [arg] (codeToStmtList code))

curriedRef :: [JsName.Name] -> JsName.Name -> Code
curriedRef args ref =
  case IntMap.lookup (length args) funcHelpers of
    Just helper -> JsExpr (JS.Call helper [JS.Ref ref])
    Nothing ->
      let addArg arg code = JsExpr (JS.Function Nothing [arg] (codeToStmtList code))
       in foldr addArg (JsExpr (JS.Call (JS.Ref ref) (map JS.Ref args))) args

funcHelpers :: IntMap.IntMap JS.Expr
funcHelpers =
  IntMap.fromList (map (\n -> (n, JS.Ref (JsName.makeF n))) [2 .. 9])

callHelpers :: IntMap.IntMap JS.Expr
callHelpers =
  IntMap.fromList (map (\n -> (n, JS.Ref (JsName.makeA n))) [2 .. 9])

-- CALLS

call :: Env -> A.Position -> Core.Expr -> [Core.Expr] -> JS.Expr
call env pos fn args =
  case Core._exprValue fn of
    Core.EGlobal q
      | isInboundCheck q ->
          let holes = inboundHoles (Core.typeOf fn)
              kept = drop holes args
           in if null kept
                then normalCall env pos (inboundCheck env pos holes) (map (jsExpr env) args)
                else globalCall env pos q (map (jsExpr env) kept)
      | isMigrateCheck q ->
          let holes = inboundHoles (Core.typeOf fn)
              kept = drop holes args
           in if null kept
                then normalCall env pos (checkRef env pos q holes) (map (jsExpr env) args)
                else globalCall env pos q (map (jsExpr env) kept)
      | isOutboundOut q ->
          let holes = outboundHoles (Core.typeOf fn)
              kept = drop holes args
           in if null kept
                then normalCall env pos (outboundOut env pos holes) (map (jsExpr env) args)
                else globalCall env pos q (map (jsExpr env) kept)
    Core.EGlobal q@(Core.QualName (ModuleName.Canonical pkg raw) name)
      | Just op <- primAt env q args -> Prim.prim op (map (jsExpr env) args)
      | pkg == Pkg.core && raw == Name.basics -> basicsCall env pos q name args
      | otherwise -> globalCall env pos q (map (jsExpr env) args)
    -- A maker takes exactly what its lambda captures; an argument past those
    -- is one `apply` added for @x |> f@, and applies the closure it answers.
    Core.EVar n
      | Set.member n (_makers env) ->
          let arity = case Core.typeOf fn of
                Core.TFun ps _ -> length ps
                _ -> length args
              (now, later) = splitAt arity (map (jsExpr env) args)
              made = JS.Call (JS.Ref (JsName.fromLocal n)) now
           in if null later then made else normalCall env pos made later
    _ ->
      normalCall env pos (jsExpr env fn) (map (jsExpr env) args)

-- | A string append's two operands, by either road to 'Prim.prim': the
-- primitive itself, or a saturated call to a binding that is one.
stringAppend :: Env -> Core.Expr -> Maybe (Core.Expr, Core.Expr)
stringAppend env e =
  case Core._exprValue e of
    Core.EPrim op [a, b]
      | isAppend op -> Just (a, b)
    Core.EApp (Core.Expr (Core.EGlobal q) _ _) args@[a, b]
      | Just op <- primAt env q args,
        isAppend op ->
          Just (a, b)
    _ -> Nothing
  where
    isAppend op =
      op `elem` map CorePrim.StrOp [CorePrim.SAppend, CorePrim.SAppendU, CorePrim.SAppendUU]

-- | A chain of string appends, its operands in order and emitted flat:
-- @'0' + '1' + '2'@. Nested as Core nests them, @a ++ b ++ c@ was
-- @a + (b + (c + …))@, and node's parser ran out of stack at a chain of 4,000
-- (review-2026-11-21 P11). Every operand is a @String@, so the first is a
-- JavaScript string and so is every partial sum, and concatenation does not
-- care how it is grouped. A JavaScript @+@ that is not an append, a @Float@
-- sum, is an operand, emitted whole, never regrouped.
appendChain :: Env -> Core.Expr -> Core.Expr -> JS.Expr
appendChain env a b =
  case map (jsExpr env) (operands a (operands b [])) of
    first : rest -> List.foldl' (JS.Infix JS.OpAdd) first rest
    [] -> error "Generate.CoreJS.Expression.appendChain: an append has two operands"
  where
    operands e later =
      case stringAppend env e of
        Just (x, y) -> operands x (operands y later)
        Nothing -> e : later

-- | The primitive this call is one of, when it is a saturated call to a
-- binding that is one.
--
-- Saturated is the whole condition beyond 'Generate.CoreJS.Prim.inlines':
-- 'Core.Prim.primArity' is what the binding's own parameter list is, so a call
-- with that many arguments substitutes them one for one. A partial application
-- is left alone and reaches the binding, which is why the binding is still
-- emitted.
primAt :: Env -> Core.QualName -> [Core.Expr] -> Maybe CorePrim.PrimOp
primAt env q args =
  case Map.lookup q (_prims env) of
    Just op
      | Prim.inlines op && length args == CorePrim.primArity op -> Just op
    _ -> Nothing

-- INBOUND.CHECK

-- | `Inbound.check`, which the compiler refers to at each type an `Inbound`
-- instance is supplied for, applied first to a function per hole (geng-lang
-- `m2-interop.md` D422, §EI23). JavaScript checks nothing (D419, D200), so
-- the holes are taken and dropped and the row, which answers the term, is
-- what is left.
isInboundCheck :: Core.QualName -> Bool
isInboundCheck (Core.QualName home name) =
  home == ModuleName.inbound && name == Name.inboundCheck

-- | The reference with @holes@ leading functions to take and drop.
inboundCheck :: Env -> A.Position -> Int -> JS.Expr
inboundCheck env pos holes =
  checkRef env pos (Core.QualName ModuleName.inbound Name.inboundCheck) holes

-- | A check's row with @holes@ leading functions to take and drop.
checkRef :: Env -> A.Position -> Core.QualName -> Int -> JS.Expr
checkRef env pos checkName holes =
  let dropped = JsName.fromLocal (Name.fromChars "_")
   in iterate (\inner -> JS.Function Nothing [dropped] [JS.Return inner]) (globalRef env pos checkName) !! holes

-- | `Migrate.check` (geng-lang `m2-beam-toptier.md` D458), `Inbound.check`'s
-- shape: no `js` program is upgraded in place, so its holes are dropped and
-- the row is what is left, as `Inbound`'s are.
isMigrateCheck :: Core.QualName -> Bool
isMigrateCheck (Core.QualName home name) =
  home == ModuleName.migrate && name == Name.migrateCheck

-- | How many holes a reference to `Inbound.check` is applied to first: the
-- leading arguments that are themselves @String -> Handle -> t@.
inboundHoles :: Core.Type -> Int
inboundHoles tipe =
  length (takeWhile isHole (arrows tipe))
  where
    arrows t =
      case t of
        Core.TForall _ _ body -> arrows body
        Core.TFun args result -> args ++ arrows result
        _ -> []
    isHole t =
      case arrows t of
        Core.TCon (Core.QualName m1 n1) [] : Core.TCon (Core.QualName m2 n2) [] : _ ->
          m1 == ModuleName.string && n1 == Name.string && m2 == ModuleName.Canonical Pkg.core (Name.fromChars "Extern") && n2 == Name.fromChars "Handle"
        _ -> False

-- OUTBOUND.OUT

-- | `Outbound.out`, which the compiler refers to at each type an `Outbound`
-- instance is supplied for, applied first to a function per hole (geng-lang
-- `m2-interop.md` D428). JavaScript converts nothing (D200), so the holes are
-- taken and dropped and the row, which answers the value, is what is left.
isOutboundOut :: Core.QualName -> Bool
isOutboundOut (Core.QualName home name) =
  home == ModuleName.outbound && name == Name.outboundOut

-- | The reference with @holes@ leading functions to take and drop.
outboundOut :: Env -> A.Position -> Int -> JS.Expr
outboundOut env pos holes =
  let dropped = JsName.fromLocal (Name.fromChars "_")
   in iterate (\inner -> JS.Function Nothing [dropped] [JS.Return inner]) (globalRef env pos outName) !! holes
  where
    outName = Core.QualName ModuleName.outbound Name.outboundOut

-- | How many holes a reference to `Outbound.out` is applied to first.
--
-- Every argument but the last is one: the reference's type is
-- @h1 -> … -> hn -> t -> Handle@, and unlike `Inbound.check`'s @String ->
-- Handle -> t@ a hole is not told apart from the subject by its shape, since
-- both answer a @Handle@.
outboundHoles :: Core.Type -> Int
outboundHoles tipe =
  max 0 (length (arrows tipe) - 1)
  where
    arrows t =
      case t of
        Core.TForall _ _ body -> arrows body
        Core.TFun args result -> args ++ arrows result
        _ -> []

-- | A call to a name whose arity is known and matched goes straight to the
-- uncurried @name$@; anything else goes through @A2@ … @A9@.
globalCall :: Env -> A.Position -> Core.QualName -> [JS.Expr] -> JS.Expr
globalCall env pos q@(Core.QualName home name) args =
  case Map.lookup q (_arities env) of
    Just n
      | n > 1 && n == length args ->
          JS.Call
            (JS.TrackedRef (_home env) pos (JsName.fromGlobalHumanReadable home name) (JsName.fromGlobalDirectFn home name))
            args
    _ -> normalCall env pos (globalRef env pos q) args

normalCall :: Env -> A.Position -> JS.Expr -> [JS.Expr] -> JS.Expr
normalCall env pos fn args =
  case IntMap.lookup (length args) callHelpers of
    Just helper -> JS.TrackedNormalCall (_home env) pos helper fn args
    Nothing -> List.foldl' (\f a -> JS.Call f [a]) fn args

-- | The operators `Basics` still has as bindings.
--
-- `Generate.JavaScript.Expression`'s table, shrinking as C13's @\@prim@
-- declarations take the entries over. @add@, @sub@, @mul@ and @negate@ left
-- with D144: they are `Num`'s methods now, one instance body per member, and
-- what each body compiles to is the primitive's — @(a + b) | 0@ at an `Int`
-- and @a + b@ at a `Float`, said once in "Generate.CoreJS.Prim" rather than
-- once per backend here.
--
-- __Two sibling tables went entirely with D145__, which is the same rule read
-- twice more. @bitwiseCall@ held the three shifts and @mathCall@ held
-- @remainderBy@; `Bits` and `Integral` made all four of them instance methods
-- over @i32_shl@, @i32_shr@, @i32_ushr@ and @i32_rem@, so the JavaScript is
-- "the primitive, and A4's clamp or A3's zero guard in Geng in front of it"
-- rather than an entry here that knows neither. @fdiv@ and @idiv@ left this
-- table for the same reason, and what is left of it is `Bool` and the two
-- application operators — nothing numeric at all.
--
-- __Every row is an inlining, not an obligation__ (D344). Since X21 `not`,
-- `xor` and `toFloat` are Geng or @\@prim@ in `Basics`, so a backend without
-- this table calls them and gets the same answer; the rows say it faster.
basicsCall :: Env -> A.Position -> Core.QualName -> Name -> [Core.Expr] -> JS.Expr
basicsCall env pos q name args =
  case args of
    [one] ->
      let arg = jsExpr env one
       in case name of
            "not" -> JS.Prefix JS.PrefixNot arg
            "toFloat" -> arg
            _ -> globalCall env pos q [arg]
    [leftE, rightE] ->
      case name of
        "apL" -> jsExpr env (apply leftE rightE)
        -- @x |> f a@ runs @x@ before @f@ and @a@, and the call @f(a, x)@
        -- runs it last (geng-lang review-2026-11-21 P4): flattened only
        -- when that cannot be seen, and otherwise `Basics.apR` called,
        -- which takes its arguments in their order.
        "apR"
          | pipeFlat rightE leftE -> jsExpr env (apply rightE leftE)
          | otherwise -> globalCall env pos q [jsExpr env leftE, jsExpr env rightE]
        _ ->
          let left = jsExpr env leftE
              right = jsExpr env rightE
           in case name of
                -- No comparison is here, and neither is @++@. `==`, `<` and
                -- the rest are `Eq`'s and `Ord`'s, so a call carries the witness
                -- as its first argument and is never the two-argument shape this
                -- matches: before the passes it has three, and after them it
                -- is a specialized copy with another name. The `lt`, `gt`, `le`,
                -- `ge` and `append` rows that were here wrote `_Utils_cmp` and
                -- `_Utils_ap`, which D333 deleted, and nothing reached them
                -- (@warts.md@ X6, checked against every post-pass golden
                -- 2026-09-18).
                -- `and` and `or` are not here since D344. `&&` and `||`
                -- lower to a `case` (`Core.Lower.Expression.shortCircuit`),
                -- so a call that reaches here is a call to the function,
                -- which evaluates both arguments; JavaScript's @&&@ would not.
                "xor" -> JS.Infix JS.OpNe left right
                _ -> globalCall env pos q [left, right]
    _ -> globalCall env pos q (map (jsExpr env) args)

-- | Whether @x |> fn@ may be written as the call 'apply' makes of it, which
-- runs @fn@'s head and arguments before @x@: when @x@ is a value, or all of
-- them are (as "Core.Pass.FoldSpec"'s @flatten@ asks).
pipeFlat :: Core.Expr -> Core.Expr -> Bool
pipeFlat fn x =
  isValue x
    || case Core._exprValue fn of
      Core.EApp h as -> all isValue (h : as)
      _ -> isValue fn

-- | An expression whose evaluation does nothing, so that when it runs cannot
-- be seen.
isValue :: Core.Expr -> Bool
isValue a =
  case Core._exprValue a of
    Core.EVar _ -> True
    Core.ELit _ -> True
    Core.EGlobal _ -> True
    Core.ELam _ _ -> True
    _ -> False

-- | @a |> f@ and @f <| a@ are the application they spell, built in Core rather
-- than in JavaScript so that the arity and operator tables see through them.
apply :: Core.Expr -> Core.Expr -> Core.Expr
apply fn value =
  case Core._exprValue fn of
    Core.EApp f args -> fn {Core._exprValue = Core.EApp f (args ++ [value])}
    _ -> fn {Core._exprValue = Core.EApp fn [value]}

-- COMPARISON

strictEq :: JS.Expr -> JS.Expr -> JS.Expr
strictEq left right =
  case left of
    JS.Int 0 -> JS.Prefix JS.PrefixNot right
    JS.Bool b -> if b then right else JS.Prefix JS.PrefixNot right
    _ ->
      case right of
        JS.Int 0 -> JS.Prefix JS.PrefixNot left
        JS.Bool b -> if b then left else JS.Prefix JS.PrefixNot left
        _ -> JS.Infix JS.OpEq left right

-- JOINS

-- | A join is a labelled block and a jump is a @break@ or a @continue@ (C15).
--
-- A join is entered from two different places and they are not the same jump.
-- From the __scope body__ a jump goes /forward/, to the code after the block;
-- from the join's __own body__ it goes /backward/, to the top of the loop. So a
-- join gets two labels, and which one a jump names depends on which of the two
-- regions it is in:
--
-- @
-- var p1, p2;                  -- the join's parameters, if it has any
-- j: while (true) {            -- entered from the body
--     \<body\>                   -- EJump j args  =>  p = args; break j;
-- }
-- j$0: while (true) {          -- only if the join's own body jumps to j
--     \<join body\>              -- EJump j args  =>  p = args; continue j$0;
-- }
-- @
--
-- One label for both is an infinite loop, which is how this was found: a
-- function's entry jump became a @continue@ of the loop it was supposed to fall
-- into.
--
-- The outer @while (true)@ never loops. An 'Core.AST.EJump' is in tail position
-- by construction, so the body either returns or breaks; it is a loop rather
-- than a bare labelled block only because `Generate.JavaScript.Builder` has
-- @While@ and not one, which is also how `Optimize.DecisionTree`'s shared
-- branches are emitted today.
--
-- Both halves collapse in the shapes that occur. "Core.Pass.Case" produces
-- parameterless joins entered only from the body, so there is no inner loop and
-- no parameter to declare; "Core.Pass.TailCall" produces one join whose body
-- /is/ the entry jump with the parameters as its arguments, so the outer block
-- disappears entirely and what is left is the @label: while (true)@ the old
-- pipeline emits for a tail-recursive function.
joins :: Env -> [Core.Bind] -> Core.Expr -> [JS.Stmt]
joins env binds body =
  case binds of
    [] -> codeToStmtList (generate env body)
    bind : rest ->
      let (name, params, joinBody0) = split bind
          enterLabel = JsName.fromLocal name
          loopLabel = JsName.makeLabel name 0
          selfJumps = jumpsTo name joinBody0
          (joinBody, makers)
            | selfJumps = lifted name params joinBody0
            | otherwise = (joinBody0, [])
          makerEnv = env {_makers = foldr (Set.insert . fst) (_makers env) makers}
          bodyEnv = withJoin name (Join enterLabel params JumpBreak) env
          joinEnv = withJoin name (Join loopLabel params JumpContinue) makerEnv
          joinStmts = codeToStmtList (generate joinEnv joinBody)
          makerStmts =
            [ JS.Vars [(JsName.fromLocal mk, JS.Function Nothing (map JsName.fromLocal fvs) (maker env stmts))]
            | (mk, (fvs, stmts)) <- makers
            ]
          loop
            | selfJumps = JS.Labelled loopLabel (JS.While (JS.Bool True) (JS.Block joinStmts))
            | otherwise = JS.Block joinStmts
       in case entryJump name rest body of
            -- The body is nothing but the jump that enters the join, so there is
            -- nothing to break out of: bind the parameters and fall in.
            Just args -> assign bodyEnv params args ++ makerStmts ++ [loop]
            Nothing ->
              declare params
                ++ [JS.Labelled enterLabel (JS.While (JS.Bool True) (JS.Block (joins bodyEnv rest body)))]
                ++ makerStmts
                ++ [loop]
  where
    split (Core.Bind binder value) =
      case Core._exprValue value of
        Core.ELam ps inner -> (Core._binderName binder, map Core._binderName ps, inner)
        _ -> (Core._binderName binder, [], value)

-- | What a maker builds: one lambda, or one member of a recursive group.
data Made
  = MadeLam Core.Expr
  | MadeRec [Core.Bind] Name

maker :: Env -> Made -> [JS.Stmt]
maker env made =
  case made of
    MadeLam lam -> [JS.Return (jsExpr env lam)]
    MadeRec binds member -> map (localBind env) binds ++ [JS.Return (JS.Ref (JsName.fromLocal member))]

-- | A closure made in a loop, made by a function of what it captures (D580,
-- geng-lang @m3-fold.md@ §FL6; gren-lang/compiler#90).
--
-- A self tail call is a @while (true)@ whose body's bindings are @var@s of the
-- enclosing function and whose parameters are reassigned at each jump, so a
-- closure made in the body captures the one variable, not that time round's
-- value: @go i acc = … go (i + 1) (pushLast (\_ -> i) acc)@ answered the last
-- @i@ from every closure. So a lambda in the loop's body that names a variable
-- the loop binds is made instead by a function declared before the loop,
-- @var $t0$mk0 = function (i, y) { return function (_) { …i…y… }; }@, called
-- with what the lambda captures, which gives the closure variables of its own.
-- That is the least a correct closure costs (one context each time round), and
-- measured cheaper on V8 than a function made and called on the spot or @let@
-- bindings per iteration (+32%, +44% and +68% over the wrong code, on a loop
-- that does nothing but make closures). A loop that makes no such closure is
-- written as it was.
--
-- A recursive group bound in the loop is the same, once per member: the
-- member's maker binds the whole group and answers that member, so two
-- members of one time round are two copies of the group, which a pure
-- function cannot tell apart.
--
-- Nothing inside a lambda is looked at: a lambda is made whole, and a loop in
-- its body is that function's own.
lifted :: Name -> [Name] -> Core.Expr -> (Core.Expr, [(Name, ([Name], Made))])
lifted join params body =
  let scoped = Set.union (Set.fromList params) (boundIn body)
      captures e = Set.toAscList (freeIn e)
      needs e = not (Set.null (Set.intersection scoped (freeIn e)))
      fresh k = Name.fromChars (Name.toChars join ++ "$mk" ++ show k)
      call_ mk fvs e =
        Core.Expr
          (Core.EApp (Core.Expr (Core.EVar mk) (Core.TFun (map snd fvs) (Core.typeOf e)) (Core.spanOf e)) [Core.Expr (Core.EVar v) t (Core.spanOf e) | (v, t) <- fvs])
          (Core.typeOf e)
          (Core.spanOf e)
      typed e = [(v, Map.findWithDefault (Core.typeOf e) v (varTypes e)) | v <- captures e]
      -- A lambda applied on the spot to all its parameters runs this time
      -- round and is kept by nothing, so it stays where it is; what its body
      -- makes is looked at. Given fewer, what it answers is a closure, and
      -- one that names a loop variable is made by a maker as any other is
      -- (review-2026-11-21 P2): @(\a b -> a + b + n) 1000@ in the loop kept
      -- the one @n@. A witness lambda is a lambda here too.
      arity lam =
        case Core._exprValue lam of
          Core.ELam ps _ -> Just (length ps)
          Core.EWitLam bs _ -> Just (length bs)
          _ -> Nothing
      inPlace n k lam =
        case Core._exprValue lam of
          Core.ELam ps b | length ps <= n -> let (b', k', m) = go k b in (lam {Core._exprValue = Core.ELam ps b'}, k', m)
          Core.EWitLam bs b | length bs <= n -> let (b', k', m) = go k b in (lam {Core._exprValue = Core.EWitLam bs b'}, k', m)
          _ -> go k lam
      goAll k es = foldl (\(done, kk, ms) x -> let (x', kk', m) = go kk x in (done ++ [x'], kk', ms ++ m)) ([], k, []) es
      go k e =
        case Core._exprValue e of
          Core.EApp fn args
            | Just _ <- arity fn ->
                let (fn', k1, m1) = inPlace (length args) k fn
                    (args', k2, m2) = goAll k1 args
                 in (e {Core._exprValue = Core.EApp fn' args'}, k2, m1 ++ m2)
          Core.EApp g@(Core.Expr (Core.EGlobal q) _ _) [x, y]
            | Just pipe <- pipeOf q ->
                let (x', k1, m1) = if pipe == "apL" then inPlace 1 k x else go k x
                    (y', k2, m2) = if pipe == "apR" then inPlace 1 k1 y else go k1 y
                 in (e {Core._exprValue = Core.EApp g [x', y']}, k2, m1 ++ m2)
          -- A join's lambda is the join's code, entered by jumps in this
          -- same function, never a closure kept: it stays where it is, and
          -- what its body makes is looked at. Lifted, its body would be
          -- written in a maker, where the join's own jumps are out of scope.
          Core.EJoin binds inner ->
            let (binds', k1, m1) =
                  foldl
                    ( \(done, kk, ms) (Core.Bind b v) ->
                        let (v', kk', m) = inPlace (maybe 0 id (arity v)) kk v
                         in (done ++ [Core.Bind b v'], kk', ms ++ m)
                    )
                    ([], k, [])
                    binds
                (inner', k2, m2) = go k1 inner
             in (e {Core._exprValue = Core.EJoin binds' inner'}, k2, m1 ++ m2)
          _
            | Just _ <- arity e
            , needs e ->
                let mk = fresh k
                    fvs = typed e
                 in (call_ mk fvs e, k + 1, [(mk, (map fst fvs, MadeLam e))])
            | Just _ <- arity e -> (e, k, [])
          Core.ELetRec binds inner
            | needs e {Core._exprValue = Core.ELetRec binds (Core.Expr (Core.ERecord []) (Core.typeOf inner) (Core.spanOf inner))} ->
                let group = Core.Expr (Core.ELetRec binds (Core.Expr (Core.ERecord []) (Core.typeOf inner) (Core.spanOf inner))) (Core.typeOf e) (Core.spanOf e)
                    fvs = typed group
                    members = [Core._bindBinder b | b <- binds]
                    made =
                      [ (fresh (k + i), (map fst fvs, MadeRec binds (Core._binderName m)))
                      | (i, m) <- zip [0 ..] members
                      ]
                    binds' =
                      [ Core.Bind m (call_ mk fvs (Core.Expr (Core.EVar (Core._binderName m)) (Core._binderType m) (Core._binderSpan m)))
                      | (m, (mk, _)) <- zip members made
                      ]
                    (inner', k', more) = go (k + length members) inner
                 in (e {Core._exprValue = Core.ELet binds' inner'}, k', made ++ more)
          _ ->
            let (e', (k', acc)) =
                  runChildren
                    ( \c (kk, acc0) ->
                        let (c', kk', m) = go kk c
                         in (c', (kk', acc0 ++ m))
                    )
                    e
                    (k, [])
             in (e', k', acc)
      (body', _, makers) = go (0 :: Int) body
   in (body', makers)

-- | @Basics.apR@ or @Basics.apL@, which 'apply' writes as the application
-- they spell.
pipeOf :: Core.QualName -> Maybe String
pipeOf (Core.QualName (ModuleName.Canonical pkg raw) name)
  | pkg == Pkg.core && raw == Name.basics && (name == "apR" || name == "apL") = Just (Name.toChars name)
  | otherwise = Nothing

-- | Every immediate subexpression rebuilt left to right, threading a state:
-- "Core.Pass.Specialize"'s child walk, so a node added to Core is handled here
-- when it is there.
runChildren :: (Core.Expr -> s -> (Core.Expr, s)) -> Core.Expr -> s -> (Core.Expr, s)
runChildren f e = runState (Specialize.childrenA (\c -> state (f c)) e)

-- | The locals an expression names and does not bind, exactly: a @let@'s
-- bindings are sequential, so a later one naming an earlier one names nothing
-- free. 'Refs.freeLocals' counts that earlier name as free, which is enough for
-- the passes that ask it whether something is closed, and too much here,
-- where each name is an argument at the maker's call and must be in scope
-- there.
freeIn :: Core.Expr -> Set Name
freeIn e =
  case Core._exprValue e of
    Core.EVar n -> Set.singleton n
    Core.ELam bs b -> Set.difference (freeIn b) (names bs)
    Core.EWitLam bs b -> Set.difference (freeIn b) (names bs)
    Core.ELet bs b ->
      foldr
        (\(Core.Bind x v) rest -> Set.union (freeIn v) (Set.delete (Core._binderName x) rest))
        (freeIn b)
        bs
    Core.ELetRec bs b -> Set.difference (Set.unions (freeIn b : map (freeIn . Core._bindValue) bs)) (names (map Core._bindBinder bs))
    Core.EJoin bs b -> Set.difference (Set.unions (freeIn b : map (freeIn . Core._bindValue) bs)) (names (map Core._bindBinder bs))
    Core.ECase scrut alts fb ->
      Set.unions
        ( freeIn scrut
            : maybe Set.empty freeIn fb
            : [Set.difference (freeIn body) (Refs.patternBinders p) | Core.Alt p body <- alts]
        )
    _ -> snd (runChildren (\c acc -> (c, Set.union acc (freeIn c))) e Set.empty)
  where
    names = Set.fromList . map Core._binderName

-- | The names an expression binds outside any lambda in it: what a loop's body
-- rebinds each time round.
boundIn :: Core.Expr -> Set Name
boundIn e =
  case Core._exprValue e of
    Core.ELam _ _ -> Set.empty
    _ ->
      Set.union
        (here (Core._exprValue e))
        (snd (runChildren (\c acc -> (c, Set.union acc (boundIn c))) e Set.empty))
  where
    here v =
      case v of
        Core.ELet bs _ -> Set.fromList (map (Core._binderName . Core._bindBinder) bs)
        Core.ELetRec bs _ -> Set.fromList (map (Core._binderName . Core._bindBinder) bs)
        Core.EJoin bs _ ->
          Set.fromList
            ( concat
                [ Core._binderName b : [Core._binderName p | Core.ELam ps _ <- [Core._exprValue v'], p <- ps]
                | Core.Bind b v' <- bs
                ]
            )
        Core.ECase _ alts _ -> Set.unions [Refs.patternBinders p | Core.Alt p _ <- alts]
        _ -> Set.empty

varTypes :: Core.Expr -> Map Name Core.Type
varTypes e =
  case Core._exprValue e of
    Core.EVar n -> Map.singleton n (Core.typeOf e)
    _ -> snd (runChildren (\c acc -> (c, Map.union acc (varTypes c))) e Map.empty)

withJoin :: Name -> Join -> Env -> Env
withJoin name join env =
  env {_tails = Map.insert name join (_tails env)}

-- | Is the whole scope body one jump into this join, with nothing else in it?
--
-- That is what "Core.Pass.TailCall" builds, and it is worth recognising because
-- the block it would otherwise need is entered once and left immediately.
entryJump :: Name -> [Core.Bind] -> Core.Expr -> Maybe [Core.Expr]
entryJump name rest body =
  case (rest, Core._exprValue body) of
    ([], Core.EJump j args) | j == name -> Just args
    _ -> Nothing

-- | @var p1, p2;@ — hoisted so that the jumps that assign them and the loop that
-- reads them are talking about the same variables. They are always assigned
-- before they are read, because a jump is the only way into the loop.
declare :: [Name] -> [JS.Stmt]
declare params =
  case params of
    [] -> []
    _ -> [JS.Vars [(JsName.fromLocal p, JS.Null) | p <- params]]

-- | Binding a join's parameters where no transfer of control is needed.
--
-- Nothing at all when the arguments /are/ the parameters, which is what a
-- function's own entry join makes them: they are the function's arguments and
-- are bound already.
assign :: Env -> [Name] -> [Core.Expr] -> [JS.Stmt]
assign env params args
  | map Just params == map varName args = []
  | otherwise = [JS.Vars [(JsName.fromLocal p, jsExpr env a) | (p, a) <- zip params args]]

varName :: Core.Expr -> Maybe Name
varName expr =
  case Core._exprValue expr of
    Core.EVar n -> Just n
    _ -> Nothing

-- | Does this expression jump to the named join?
--
-- It answers whether the join's own body is a loop, which is the only thing
-- that decides between the two labels. A jump inside a lambda would be a
-- violation of C15's rule — a join is not a value and cannot be captured — so
-- there is no scope to stop at.
jumpsTo :: Name -> Core.Expr -> Bool
jumpsTo name = go
  where
    go (Core.Expr value _ _) =
      case value of
        Core.EJump j args -> j == name || any go args
        Core.ELam _ b -> go b
        Core.EApp f as -> go f || any go as
        Core.ELet bs b -> any bindGo bs || go b
        Core.ELetRec bs b -> any bindGo bs || go b
        -- A nested join may shadow the name, in which case a jump inside it is
        -- the inner one's. Shadowing does not happen — the passes take fresh
        -- names — and treating it as a jump here would only cost an unused
        -- label, never a wrong one.
        Core.EJoin bs b -> any bindGo bs || go b
        Core.ECase s as f -> go s || any altGo as || maybe False go f
        Core.ECtor _ _ as -> any go as
        Core.ERecord fs -> any (go . snd) fs
        Core.EUpdate b fs _ -> go b || any (go . snd) fs
        Core.EAccess b _ -> go b
        Core.EArray as -> any go as
        Core.EPrim _ as -> any go as
        Core.ETyLam _ b -> go b
        Core.ETyApp b _ -> go b
        Core.EWitLam _ b -> go b
        Core.EWitApp b as -> go b || any go as
        Core.EVar _ -> False
        Core.EGlobal _ -> False
        Core.ELit _ -> False
        Core.ECrash _ -> False
    bindGo = go . Core._bindValue
    altGo (Core.Alt _ b) = go b

-- | Entering a join: assign its parameters, then transfer.
--
-- Through temporaries, because an argument may read the parameter it is about to
-- overwrite — @loop (b) (a)@ — which is exactly why
-- `Generate.JavaScript.Expression.generateTailCall` does the same.
jump :: Env -> Name -> [Core.Expr] -> [JS.Stmt]
jump env name args =
  case Map.lookup name (_tails env) of
    Nothing ->
      error ("Generate.CoreJS: jump to a join that is not in scope: " ++ Name.toChars name)
    Just (Join label params kind) ->
      let pairs = zip params (map (jsExpr env) args)
          transfer =
            case kind of
              JumpBreak -> JS.Break (Just label)
              JumpContinue -> JS.Continue (Just label)
       in case pairs of
            [] -> [transfer]
            _ ->
              JS.Vars [(JsName.makeTemp p, value) | (p, value) <- pairs]
                : [ JS.ExprStmt (JS.Assign (JS.LRef (JsName.fromLocal p)) (JS.Ref (JsName.makeTemp p)))
                  | (p, _) <- pairs
                  ]
                ++ [transfer]

-- CASE

-- | Alternatives tested in source order, as a chain of @if@ statements.
--
-- A shared test is repeated and __no branch body is ever duplicated__, which is
-- what makes this correct without a decision tree. `Core.Pass.Case` is where
-- decision trees live, and after it has run the chain this builds is one test
-- deep per alternative — which is why the same emitter serves both.
caseOf :: Env -> Core.Expr -> [Core.Alt] -> Maybe Core.Expr -> [JS.Stmt]
caseOf env scrutinee alts fallback =
  case Core._exprValue scrutinee of
    -- A scrutinee that is already a variable is tested where it stands, which is
    -- the shortcut @Optimize.Expression@ took and `Core.Pass.Case` relies on.
    Core.EVar name ->
      chain env (JS.Ref (JsName.fromLocal name)) alts fallback
    _ ->
      let root = JsName.makeTemp (Name.fromVarIndex (_depth env))
          inner = env {_depth = _depth env + 1}
       in JS.Var root (jsExpr env scrutinee)
            : chain inner (JS.Ref root) alts fallback

chain :: Env -> JS.Expr -> [Core.Alt] -> Maybe Core.Expr -> [JS.Stmt]
chain env root alts fallback =
  case alts of
    [] ->
      case fallback of
        Just f -> codeToStmtList (generate env f)
        Nothing -> error "Generate.CoreJS: a case with no alternatives"
    [alt]
      | Nothing <- fallback ->
          -- The last alternative is the fallback when there is no other: every
          -- `ECase` the lowering produces is exhaustive, which is why
          -- `Core.AST.ECase`'s own fallback is a `Maybe`.
          branch env root alt
    alt@(Core.Alt pattern _) : rest ->
      let (tests, _) = match env root pattern
          test = List.foldl1' (JS.Infix JS.OpAnd) tests
          taken = branch env root alt
       in if null tests
            then taken
            else
              if ends taken
                then JS.IfStmt test (JS.Block taken) JS.EmptyStmt : chain env root rest fallback
                else [JS.IfStmt test (JS.Block taken) (JS.Block (chain env root rest fallback))]

-- | Whether statements never run on past their last: a @return@, a @throw@, a
-- jump, or an @if@ whose arms both end. A branch that ends is followed by the
-- next alternative's test rather than holding it in its @else@, so a chain of
-- @n@ alternatives is @n@ statements and not @n@ nested blocks, which V8's
-- parser recursed on and refused past about 4,000 (geng-lang @m3-sweep.md@
-- D651, §SW30 item 2). 'conditional' reads either shape as the same
-- conditional expression.
ends :: [JS.Stmt] -> Bool
ends stmts =
  case reverse stmts of
    [] -> False
    final : _ -> endsStmt final
  where
    endsStmt stmt =
      case stmt of
        JS.Return _ -> True
        JS.Throw _ -> True
        JS.Break (Just _) -> True
        JS.Continue (Just _) -> True
        JS.Block inner -> ends inner
        JS.IfStmt _ yes no -> endsStmt yes && endsStmt no
        _ -> False

branch :: Env -> JS.Expr -> Core.Alt -> [JS.Stmt]
branch env root (Core.Alt pattern body) =
  let (_, binds) = match env root pattern
   in binds ++ codeToStmtList (generate env body)

-- | What a pattern tests, and what it binds, against a value already in hand.
--
-- One walk, two answers: a naive matcher needs the tests without the bindings,
-- to decide whether to take the branch, and the bindings without the tests
-- inside it.
match :: Env -> JS.Expr -> Core.Pattern -> ([JS.Expr], [JS.Stmt])
match env value pattern =
  case pattern of
    Core.PWild -> ([], [])
    Core.PVar binder -> ([], [JS.Var (JsName.fromLocal (Core._binderName binder)) value])
    Core.PAs binder inner ->
      let (tests, binds) = match env value inner
       in (tests, JS.Var (JsName.fromLocal (Core._binderName binder)) value : binds)
    Core.PLit lit -> ([strictEq value (patternLiteral lit)], [])
    Core.PRecord fields ->
      collect [match env (JS.Access value (generateField (_mode env) f)) p | (f, p) <- fields]
    Core.PArray items Nothing ->
      let subs = Index.indexedMap (\i p -> match env (arr "_Arr_get" [value, JS.Int (Index.toMachine i)]) p) items
          (tests, binds) = collect subs
          arr name as = JS.Call (JS.Ref (JsName.fromLocalHumanReadable name)) as
       in (JS.Infix JS.OpEq (arr "_Arr_len" [value]) (JS.Int (length items)) : tests, binds)
    Core.PArray _ (Just _) ->
      error "Generate.CoreJS: an array pattern with a tail — the frontend has no syntax for one"
    Core.PCtor name _ args
      | isBool name ->
          let Core.QualName _ short = name
           in ([if short == Name.true then value else JS.Prefix JS.PrefixNot value], [])
      | otherwise ->
          let c = lookupCtor env name
              subs =
                case (_ctorShape c, _ctorFlat c, args) of
                  (Unbox, _, _) -> [match env (unboxed env value) p | p <- args]
                  (_, Just names, [p]) -> [flatMatch env value names p]
                  _ -> Index.indexedMap (\i p -> match env (JS.Access value (JsName.fromIndex i)) p) args
              (tests, binds) = collect subs
           in (ctorTest env c value ++ tests, binds)
  where
    collect subs = (concatMap fst subs, concatMap snd subs)

-- | A pattern on a flat constructor's record. The constructor holds the
-- record's fields itself, so a record pattern reads them off it; a name for the
-- record as a whole is bound to the record built back ('flatRecord').
flatMatch :: Env -> JS.Expr -> [Name] -> Core.Pattern -> ([JS.Expr], [JS.Stmt])
flatMatch env value names p =
  case p of
    Core.PAs binder inner ->
      let (tests, binds) = flatMatch env value names inner
       in (tests, JS.Var (JsName.fromLocal (Core._binderName binder)) (flatRecord env value names) : binds)
    Core.PVar _ -> match env (flatRecord env value names) p
    _ -> match env value p

-- | A datatype with one constructor is irrefutable, so it gets no test — which
-- is also what keeps an unboxed constructor from being compared against its own
-- payload. `Optimize.DecisionTree` drops the same tests.
ctorTest :: Env -> Ctor -> JS.Expr -> [JS.Expr]
ctorTest env c value
  | _ctorAlts c <= 1 = []
  | otherwise =
      let seen =
            case (_mode env, _ctorShape c) of
              (Mode.Prod _, Enum) -> value
              (Mode.Prod _, Unbox) -> value
              _ -> JS.Access value JsName.dollar
       in [strictEq seen (tagValue env c)]

unboxed :: Env -> JS.Expr -> JS.Expr
unboxed env value =
  case _mode env of
    Mode.Dev -> JS.Access value (JsName.fromIndex Index.first)
    Mode.Prod _ -> value

-- | The value a pattern's literal is compared against, which is the same
-- JavaScript the expression case emits and not a second opinion about it.
--
-- It used to be one 'JS.Int' for every integer width, which was right while
-- @Int@ was the only integer there was and silently wrong afterwards: a
-- @Int64@ is a @BigInt@ at run time (D74) and @42n === 42@ is @false@, so
-- @when (n : Int64) is 42 ->@ compiled and then matched nothing. Nothing asked
-- until §I18, because 'Type.Constrain.Pattern' had constrained every literal
-- pattern to @Int@ and no such program could be written.
patternLiteral :: Core.Literal -> JS.Expr
patternLiteral lit =
  case lit of
    Core.LInt n -> JS.Int (fromIntegral n)
    Core.LInt64 n -> bigint (toInteger n)
    Core.LUInt32 n -> JS.Int (fromIntegral n)
    Core.LUInt64 n -> bigint (toInteger n)
    Core.LBigInt n -> bigint n
    Core.LString text -> JS.String (text_ (Utf8.toChars text))
    -- A character pattern tests the code point, which is what the expression
    -- case emits for the same literal (C8, `docs/m1b-str.md` §T12).
    Core.LChar code -> JS.Int (fromIntegral code)
    Core.LFloat _ -> error "Generate.CoreJS: a float pattern — the frontend rejects one"
    Core.LFloat32 _ -> error "Generate.CoreJS: a float pattern — the frontend rejects one"

-- | A @BigInt@ literal: the digits with an @n@ after them, the way 'literal'
-- writes one.
bigint :: Integer -> JS.Expr
bigint n = JS.Float (B.string7 (show n ++ "n"))

-- SPANS

start :: Core.Span -> A.Position
start (Core.Span _ row col _ _) = A.Position (fromIntegral row) (fromIntegral col)

region :: Core.Span -> A.Region
region (Core.Span _ r1 c1 r2 c2) =
  A.Region (A.Position (fromIntegral r1) (fromIntegral c1)) (A.Position (fromIntegral r2) (fromIntegral c2))
