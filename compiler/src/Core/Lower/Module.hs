{-# OPTIONS_GHC -Wall #-}

-- | Lower a canonical module to Core.
--
-- The declaration half: definitions, datatypes and exports. It is the
-- assembling step — "Core.Lower.Expression" and "Core.Lower.Type" do the
-- translating — and its own decisions are these.
--
-- __The file table names modules, not files__ (C5). C2 writes the table as
-- @FileId -> FilePath@, but a path is where a machine happened to keep the
-- source: absolute on one machine, package-relative on another, and different
-- again when the same package is built from a tarball. C10's gate is that two
-- frontends produce byte-identical Core, and a path cannot survive it. A
-- canonical module name is stable, identifies the source exactly as precisely,
-- and is already on the module being lowered. Resolving one to a path for an
-- error message is the build system's job and it already does it.
--
-- __The definitions are in C14's order__, not the one `Canonical` arrived at.
-- Canonical's is @Data.Graph.stronglyConnComp@'s, which is deterministic and
-- unwritten — @docs/m1a-determinism.md@ §T2 — so it is replaced here by the
-- order "Core.Order" specifies and the linker already used: dependency order,
-- least-named ready group first, a group's members by name. The binds are one
-- flat list and 'Core.AST._moduleDefsRec' names the groups of more than one, so
-- a backend that has to emit a mutually recursive group together still can.
--
-- __A @main@ is a declaration.__ What a runtime does with it is chosen by its
-- type, which the emitted code no longer has, so Core records the choice (C19).
-- An @effect module@'s manager (C17) and a @port@ (C18) were declarations of
-- the same kind until they left with @Platform@ (@m1b-source.md@ §SO19).
module Core.Lower.Module
  ( lower,
    MainOf (..),
    mainOf,
  )
where

import AST.Canonical qualified as Can
import AST.Utils.Type qualified as Type
import Core.AST qualified as Core
import Core.Lower.Expression qualified as Expr
import Core.Lower.Literal qualified as Literal
import Core.Lower.Type (lowerAlias, lowerAnnotation, lowerClass, lowerType, lowerUnion)
import Core.Order qualified as Order
import Core.Refs qualified as Refs
import Data.List qualified as List
import Data.Map qualified as Map
import Data.Name (Name)
import Data.Name qualified as Name
import Data.Set qualified as Set
import Gren.ModuleName qualified as ModuleName
import Gren.Platform qualified as P
import Reporting.Annotation qualified as A
import Type.Resolve qualified as Resolve

lower ::
  P.Platform ->
  Map.Map Name Can.Annotation ->
  Map.Map Can.NodeId Can.Type ->
  Map.Map Can.NodeId Core.Type ->
  Resolve.Elaboration ->
  Can.Module ->
  Core.Module
lower platform annotations types coreTypes elaboration modul =
  let home = Can._name modul
      env =
        Expr.Env
          selfFile
          types
          coreTypes
          (Resolve._uses elaboration)
          (Resolve._params elaboration)
          (Resolve._inferred elaboration)
          0
      witnessesOf i =
        Map.findWithDefault [] (Can.instanceKey (Can._in_head i)) (Resolve._instanceParams elaboration)
      instances = Map.elems (Can._instances modul)
      (externDefs, valueDefs) =
        List.partition isExternDef (concatMap group (declGroups (Can._decls modul)))
      defs =
        definitions home $
          map (Expr.def env) valueDefs
            ++ concatMap (\i -> instanceBinds env (witnessesOf i) i) instances
   in Core.Module
        { Core._moduleName = home,
          Core._moduleFiles = Map.singleton selfFile home,
          Core._moduleData =
            [ withDocs (Can._ctorDocs modul) . withElements env (Can._ctorElements modul) . withContracts env (Can._ctorRefinements modul) union $
                lowerUnion
                  (if Can.isAbstract (Can._exports modul) name then Core.Abstract else Core.Transparent)
                  (Set.member name (Can._affines modul))
                  home
                  name
                  union
            | (name, union) <- Map.toAscList (Can._unions modul)
            ],
          Core._moduleClasses =
            [lowerClass home name decl | (name, decl) <- Map.toAscList (Can._classes modul)],
          Core._moduleInstances =
            [lowerInstance env i | i <- instances],
          Core._moduleDefs = concat defs,
          Core._moduleDefsRec =
            [map (Core.QualName home . bindName) g | g <- defs, length g > 1],
          Core._moduleExports = map (Core.QualName home) (exports modul),
          Core._moduleMain = mainFrom (mainOf platform annotations),
          Core._moduleExterns =
            List.sortOn
              (Core._binderName . Core._externBinder)
              (map (externOf env) externDefs ++ concatMap (externWithBody env annotations (Can._externBodies modul)) valueDefs),
          Core._moduleInline = map (Core.QualName home) (Set.toAscList (Can._inlines modul)),
          Core._moduleMeasures = map (Core.QualName home) (Set.toAscList (Can._measures modul)),
          Core._moduleCandidates = map (Core.QualName home) (Set.toAscList (Can._candidates modul)),
          Core._moduleMeant =
            [ Core.Meant (Core.QualName reasonHome reason) (Expr.span env region)
            | Can.Meant region reasonHome _ reason <- Can._meant modul
            ],
          Core._moduleAliases =
            [ a
                { Core._aliasInvariant = Expr.ctorNamed env body <$> Can.aliasInvariant alias,
                  Core._aliasElements = map (Expr.fieldElement env) elements
                }
            | (name, alias@(Can.Alias _ body _ elements)) <- Map.toAscList (Can._aliases modul),
              Just a <- [lowerAlias home name alias]
            ],
          Core._moduleSignatures = Expr.signatures env valueDefs,
          Core._moduleTyped = Expr.typed env valueDefs
        }

-- | A data declaration's constructors given their contracts, each whose
-- argument is a refined alias or a refined record (geng-lang
-- @m4-refine-t1.md@ TO13).
withContracts :: Expr.Env -> Map.Map Name Can.AliasRefinement -> Can.Union -> Core.DataDecl -> Core.DataDecl
withContracts env refinements (Can.Union _ ctors _ _) decl =
  let argOf name = [t | Can.Ctor n _ _ [t] <- ctors, n == name]
      contract c =
        case (Map.lookup (Core._qnName (Core._ctorName c)) refinements, argOf (Core._qnName (Core._ctorName c))) of
          (Just refinement, [argType]) -> c {Core._ctorRefinement = Just (Expr.ctorNamed env argType refinement)}
          _ -> c
   in decl {Core._dataCtors = map contract (Core._dataCtors decl)}

-- | A data declaration's constructors given the elements their record
-- arguments' fields name (geng-lang @m4-refine-wrap.md@ §WR62).
withElements :: Expr.Env -> Map.Map Name [Can.Refinement] -> Core.DataDecl -> Core.DataDecl
withElements env elements decl =
  let given c =
        case Map.lookup (Core._qnName (Core._ctorName c)) elements of
          Just es -> c {Core._ctorElements = map (Expr.named env) es}
          Nothing -> c
   in decl {Core._dataCtors = map given (Core._dataCtors decl)}

-- | A data declaration's constructors given their doc comments (geng-lang
-- @m4-refine-t1.md@ TO24).
withDocs :: Map.Map Name Name -> Core.DataDecl -> Core.DataDecl
withDocs docs decl =
  decl {Core._dataCtors = map (\c -> c {Core._ctorDoc = Map.lookup (Core._qnName (Core._ctorName c)) docs}) (Core._dataCtors decl)}

-- EXTERNS

-- | Whether a definition is an @\@extern@ declaration, whose body is the
-- 'Can.VarExtern' "Canonicalize.Module" put there.
isExternDef :: Can.Def -> Bool
isExternDef d =
  case d of
    Can.TypedDef _ _ _ (Can.Expr _ _ (Can.VarExtern {})) _ _ -> True
    _ -> False

-- | An extern declaration as Core's entry for it (D196). Its binder is written
-- as any top-level binder is, against no enclosing span.
externOf :: Expr.Env -> Can.Def -> Core.Extern
externOf env d =
  case d of
    Can.TypedDef (A.At region name) _ _ (Can.Expr _ _ (Can.VarExtern _ impls isPure _)) result _ ->
      Core.Extern
        { Core._externBinder = Core.Binder name (lowerType result) (Expr.span env region),
          Core._externImpls = map externImpl impls,
          Core._externPure = isPure,
          Core._externHasBody = False
        }
    _ ->
      error "Core.Lower.Module.externOf: not an extern definition"

-- | The entry for an extern with a Geng body (D222), whose definition is
-- lowered as any other and stays among the module's bindings under the same
-- name. The binder's type is the declaration's.
externWithBody :: Expr.Env -> Map.Map Name Can.Annotation -> Map.Map Name Can.ExternBody -> Can.Def -> [Core.Extern]
externWithBody env annotations bodies d =
  case d of
    Can.TypedDef (A.At region name) _ _ _ _ _
      | Just (Can.ExternBody impls isPure) <- Map.lookup name bodies,
        Just (Can.Forall _ tipe) <- Map.lookup name annotations ->
          [ Core.Extern
              { Core._externBinder = Core.Binder name (lowerType tipe) (Expr.span env region),
                Core._externImpls = map externImpl impls,
                Core._externPure = isPure,
                Core._externHasBody = True
              }
          ]
    _ ->
      []

externImpl :: Can.ExternImpl -> Core.ExternImpl
externImpl (Can.ExternImpl language names) =
  Core.ExternImpl
    { Core._implLanguage =
        case language of
          Can.ExternJs -> Core.ExternJs
          Can.ExternErlang -> Core.ExternErlang
          Can.ExternC -> Core.ExternC,
      Core._implNames = map Literal.decodeText names
    }

-- | An instance declaration (@docs/m1b-classes.md@ §G22.4).
--
-- __The head is a @TForall@__ when the instance has a context.
-- @instance Eq a => Eq (Array a)@ lowers its head to
-- @forall a. (Eq a) => Array a@, which is 'lowerAnnotation' on the head read
-- as the annotation it is — the same function, the same sorted constraint
-- list, and no second way of writing a constrained type down.
--
-- __A method's body is a top-level binding and the declaration names it__
-- (D123, §G23). It was the body itself until resolution existed, on the
-- grounds that an instance method has no name anything may refer to. A
-- resolved call is a reference, and a reference needs a name — so the method
-- gets a compiler-made one, and the instance holds an 'Core.EGlobal' to it
-- rather than a second copy of the code. Nothing written can collide with the
-- name, because a Gren identifier has no @$@ in it.
--
-- Every instance is 'Core.Written'. 'Core.Derived' is @\@derive@'s, and
-- nothing produces one until verb 4.
lowerInstance :: Expr.Env -> Can.Instance -> Core.InstanceDecl
lowerInstance env (Can.Instance head_ origin methods) =
  let Can.Class classHome className = Can._ih_class head_
   in Core.InstanceDecl
        { Core._instClass = Core.QualName classHome className,
          Core._instHead =
            lowerAnnotation (Can.Forall (Can._ih_context head_) (Can.instanceType head_)),
          Core._instOrigin = lowerOrigin origin,
          Core._instMethods =
            [ (name, reference (Can._ih_home head_) (Can.instanceMethodName head_ name) bind)
            | (name, bind) <- instanceBindsBy env head_ methods
            ]
        }

-- | Who wrote it (`classes.md` §2.1). Core distinguishes the two and nothing
-- reads the difference yet; @\@derive@ is the only thing that produces
-- 'Core.Derived'.
lowerOrigin :: Can.Origin -> Core.Origin
lowerOrigin origin =
  case origin of
    Can.Written -> Core.Written
    Can.Derived -> Core.Derived

-- | The bindings an instance becomes: one per method, plus its witness.
instanceBinds :: Expr.Env -> [(Name, Can.Type)] -> Can.Instance -> [Core.Bind]
instanceBinds env params (Can.Instance head_ _ methods) =
  witnessBind params head_ : map snd (instanceBindsBy env head_ methods)

-- | An instance's method table, as an ordinary binding — D125.
--
-- D123 made an instance's methods bindings because a resolved call has to name
-- the code it calls. A witness is the same argument one level up: a call at a
-- /type variable/ has to name the table it is handed, and passing one means
-- there is a value to pass. So the table is a record of the instance's own
-- methods, bound under the name the head already publishes, and every pass,
-- the linker, DCE and each backend treat it as the definition it is — an
-- instance nothing needs a witness for costs nothing, exactly as an instance
-- nothing calls does.
--
-- An instance with a context builds a table from tables, so its binding is a
-- 'Core.EWitLam' over the same context its methods are quantified by, in the
-- same 'Can.contextOrder'. That is the recursive case of §G23.6: the witness
-- for @Eq (Array Int)@ is this binding applied to the witness for @Eq Int@,
-- and building it is what fails when there is no @Eq Int@ — which is why an
-- instance's context is now discharged rather than ignored.
witnessBind :: [(Name, Can.Type)] -> Can.InstanceHead -> Core.Bind
witnessBind params head_ =
  let sp = zeroSpan
      context = Can._ih_context head_
      methods = Can._ih_methods head_
      recordType = Resolve.witnessRecord methods
      binders = [Core.Binder name (lowerType tipe) sp | (name, tipe) <- params]
      passed = [Core.Expr (Core.EVar n) t sp | Core.Binder n t _ <- binders]
      field (name, tipe) =
        let global =
              Core.Expr
                (Core.EGlobal (Core.QualName (Can._ih_home head_) (Can.instanceMethodName head_ name)))
                (lowerType tipe)
                sp
         in ( name,
              case passed of
                [] -> global
                _ -> Core.Expr (Core.EWitApp global passed) (lowerType tipe) sp
            )
      table =
        Core.Expr
          (Core.ERecord (map field (Map.toAscList methods)))
          (lowerType recordType)
          sp
   in case binders of
        [] ->
          Core.Bind (Core.Binder (Can._ih_witness head_) (lowerType recordType) sp) table
        _ ->
          Core.Bind
            (Core.Binder (Can._ih_witness head_) (lowerAnnotation (Can.Forall context recordType)) sp)
            (Core.Expr (Core.EWitLam binders table) (lowerType recordType) sp)

instanceBindsBy :: Expr.Env -> Can.InstanceHead -> Map.Map Name Can.Def -> [(Name, Core.Bind)]
instanceBindsBy env head_ methods =
  [ (name, rename (Can.instanceMethodName head_ name) (Expr.def env d))
  | (name, d) <- Map.toAscList methods
  ]

rename :: Name -> Core.Bind -> Core.Bind
rename name bind =
  bind {Core._bindBinder = (Core._bindBinder bind) {Core._binderName = name}}

-- | A reference to a binding, carrying the type and the span of what it names.
reference :: ModuleName.Canonical -> Name -> Core.Bind -> Core.Expr
reference home name bind =
  let value = Core._bindValue bind
   in Core.Expr (Core.EGlobal (Core.QualName home name)) (Core._exprType value) (Core._exprSpan value)

-- | What a module's @main@ is, or why it is not one (C19).
--
-- Every answer, not just the good ones. `Nitpick.Main` turns the last two into
-- the errors that reject the module, and 'lower' keeps only 'IsMain', so there
-- is one classification of @main@ in the compiler and two readers of it. It was
-- two classifications until the old pipeline was retired: this one and
-- @Optimize.Module.addDefHelp@, agreeing case for case by inspection, which is
-- an obligation nobody could check.
data MainOf
  = -- | The module declares no @main@.
    NoMain
  | -- | A @main@ this platform knows how to run.
    IsMain Core.Main
  | -- | A @main@ whose type this platform cannot run, with the type names it
    -- can, for @Reporting.Error.Main.BadType@.
    NotRunnable Can.Type [String]
  | -- | A @Task@ that is not a @Task Never {}@, for
    -- @Reporting.Error.Main.BadTask@: whether its error type is the wrong one,
    -- and whether its answer is.
    BadTask Can.Type Bool Bool
  | -- | A @main@ in a library for @runtime = "host"@, which has none: its
    -- exports are the values its module exposes (geng-lang @m3-embed.md@
    -- D619).
    MainOnHost

-- | The classification, from the module's annotations and the platform.
--
-- The platform decides whether a @main@ can run at all: @node@ and @browser@
-- run a task (D1092, geng-lang @browser.md@ §BR7, amending D273). @main : String@, @main : Html msg@ and @Platform.Program@ left
-- with @Platform@ (§SO19, D273), and are refused here as any other type is.
mainOf :: P.Platform -> Map.Map Name Can.Annotation -> MainOf
mainOf platform annotations =
  case Map.lookup Name._main annotations of
    Nothing -> NoMain
    Just _ | platform == P.Host -> MainOnHost
    Just (Can.Forall freeVars tipe) ->
      case Type.deepDealias tipe of
        Can.TType hm nm [err, answer]
          | runsTasks platform && hm == ModuleName.taskInternal && nm == Name.task ->
              let badErr = not (isNever err || unconstrained freeVars err)
                  badAnswer = not (isUnit answer || unconstrained freeVars answer)
               in if badErr || badAnswer then BadTask tipe badErr badAnswer else IsMain Core.MainTask
        _ -> NotRunnable tipe (runnableOn platform)

-- | A @main : Task e a@ is runnable when nothing can reach the end of the
-- program but completion (D72, @m1b-source.md@ §SO12, D256): @e@ is @Never@ and
-- @a@ is @{}@, or either is a variable nothing constrains. @Task x {}@ is what
-- an unannotated @main = Console.write "hi"@ infers, and a task that can fail
-- with /any/ error is one that cannot fail with a particular one — so the
-- variable is as safe as @Never@ and refusing it would only make an annotation
-- compulsory. A constrained variable is not: @Task.fail 3@ is a @Task number a@.
isNever :: Can.Type -> Bool
isNever t =
  case t of
    Can.TType hm nm [] -> hm == ModuleName.basics && nm == Name.fromChars "Never"
    _ -> False

isUnit :: Can.Type -> Bool
isUnit t =
  case t of
    Can.TRecord fields Nothing -> Map.null fields
    _ -> False

unconstrained :: Can.FreeVars -> Can.Type -> Bool
unconstrained freeVars t =
  case t of
    Can.TVar name -> null (Map.findWithDefault [] name freeVars)
    _ -> False

-- | Whether a platform runs a task @main@.
runsTasks :: P.Platform -> Bool
runsTasks platform =
  not (null (runnableOn platform))

-- | The type names a platform's @main@ may have, as the error prints them.
runnableOn :: P.Platform -> [String]
runnableOn platform =
  case platform of
    P.Browser -> ["Task Never {}"]
    P.Node -> ["Task Never {}"]
    P.Common -> []
    P.Host -> []

-- | What 'lower' keeps. A module that is not rejected has no other answer.
mainFrom :: MainOf -> Maybe Core.Main
mainFrom m =
  case m of
    IsMain main -> Just main
    NoMain -> Nothing
    NotRunnable _ _ -> Nothing
    BadTask {} -> Nothing
    MainOnHost -> Nothing

-- | The module's definitions, grouped and ordered by C14.
--
-- The dependency relation is the one "Core.Program" links with — every global
-- a definition's body refers to, from inside a lambda as much as beside it —
-- restricted to this module's own names. Canonical's relation is narrower: a
-- definition that takes arguments is given no edges at all (@toNodeTwo@),
-- because a function body does not run when the definition is elaborated. That
-- is the right relation for deciding *evaluation* order and the wrong one for a
-- specified *emission* order, and using the linker's here is what makes linking
-- a single module reproduce the order the module already has.
definitions :: ModuleName.Canonical -> [Core.Bind] -> [[Core.Bind]]
definitions home binds =
  let byName = Map.fromList [(bindName b, b) | b <- binds]
      deps =
        Map.fromList
          [ ( bindName b,
              Set.fromList
                [ n
                | Core.QualName h n <- Set.toList (Refs._refGlobals (Refs.refsIn (Core._bindValue b))),
                  h == home
                ]
            )
          | b <- binds
          ]
   in [[byName Map.! n | n <- g] | g <- Order.groups (map bindName binds) deps]

bindName :: Core.Bind -> Name
bindName = Core._binderName . Core._bindBinder

-- | The one file a module's spans point into: itself.
--
-- A Core→Core pass that inlines across a module boundary adds the other
-- module's entry as it does so; nothing at M1a moves a node between modules.
selfFile :: Core.FileId
selfFile = Core.FileId 0

-- | The span generated code carries: this module's file, and no position in it.
zeroSpan :: Core.Span
zeroSpan = Core.Span selfFile 0 0 0 0

-- DECLARATIONS

data Group
  = Single Can.Def
  | Recursive [Can.Def]

group :: Group -> [Can.Def]
group g =
  case g of
    Single d -> [d]
    Recursive ds -> ds

declGroups :: Can.Decls -> [Group]
declGroups decls =
  case decls of
    Can.Declare d rest -> Single d : declGroups rest
    Can.DeclareRec d others rest -> Recursive (d : others) : declGroups rest
    Can.SaveTheEnvironment -> []

defName :: Can.Def -> Name
defName d =
  case d of
    Can.Def _ (A.At _ name) _ _ -> name
    Can.TypedDef (A.At _ name) _ _ _ _ _ -> name

-- EXPORTS

-- | The module's exported __values__, sorted by name (C6).
--
-- Types and aliases are not values: an alias does not survive lowering at all,
-- and a datatype is in 'Core.AST._moduleData' whether or not it is exposed.
-- What is left is definitions and operators. An operator is exported under its
-- symbol while the value it names is an ordinary function, so it is that
-- function that goes in the list.
--
-- Sorted rather than taken in the order the two branches produce: @exposing (..)@
-- would otherwise inherit the declaration order, and an explicit @exposing@ list
-- is ascending by /exposed/ name, which is not the same list when an operator
-- exports a differently named function.
exports :: Can.Module -> [Name]
exports modul =
  List.sort $
    case Can._exports modul of
      Can.ExportEverything _ ->
        concatMap (map defName . group) (declGroups (Can._decls modul))
          ++ concatMap (binopTarget modul) (Map.elems (Can._binops modul))
      Can.Export exposed ->
        concat
          [ case entry of
              Can.ExportValue -> [name]
              Can.ExportBinop -> maybe [] (binopTarget modul) (Map.lookup name (Can._binops modul))
              _ -> []
          | (name, A.At _ entry) <- Map.toAscList exposed
          ]

-- | The declaration an exported infix keeps alive, if it names one.
--
-- Nothing when it names a class method (D138, §G35): a method has no
-- declaration to be a root of, and what an importer's use of the operator
-- reaches is the instance binding, which is a root because the instance is
-- (§G26).
binopTarget :: Can.Module -> Can.Binop -> [Name]
binopTarget modul (Can.Binop_ _ _ name) =
  if any (Map.member name . Can._cl_methods) (Map.elems (Can._classes modul))
    then []
    else [name]
