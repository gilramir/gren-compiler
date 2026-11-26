{-# OPTIONS_GHC -Wall #-}

-- | Core's well-formedness, checked after a pass (geng-lang
-- @docs/review-2026-11-21.md@ §8.5): what every pass assumes of the Core it
-- is given and none checks. A pass that breaks one of these makes Core a
-- later pass or a backend reads wrongly, and the program answers wrongly, or
-- only fails far from the cause.
--
--   * every 'EVar' names a binder in scope, and every 'EJump' a join in scope;
--   * every 'EGlobal' names a top-level binding or an extern of the program;
--   * no binder shadows one in scope (Gren has no shadowing, and passes rely
--     on a name meaning one binder);
--   * a module's top-level names are its own once each;
--   * a constructor is applied to as many arguments as it has fields, and a
--     pattern on it matches as many;
--   * a primitive is saturated;
--   * a call has no more arguments than its function's type has parameters
--     (C3 collapses an arrow maximally, so a call can never need to go on
--     past them). A call short of them is a partial application, which
--     lowering makes of a pipe's function (@pushFirst head <| …@) and every
--     backend takes;
--   * no local is read after it was handed to a write in place, a
--     parameter "Core.Writes" finds written or a @dict_edit@'s node: what
--     "Core.Pass.Transient" makes looks pure, and a pass that moves a read
--     past the write makes the read answer what was written (review P1,
--     geng-lang @m3-floatin.md@ §FI16).
--
--   * a call's argument is not of a type its parameter's can never be: two
--     different type constructors, found through constructors and functions
--     that match (review-2026-11-21 T10, §8.5). T1's Core applied an
--     @Int -> Int@ to a @Float@.
--
-- Types are compared no further than that: the passes keep types that differ
-- in a type variable's name and agree in every other way, so a variable is
-- taken to be anything, and records and quantified types are not compared.
module Core.Lint
  ( check,
    checked,
  )
where

import Core.AST qualified as Core
import Core.Pretty qualified as Pretty
import Core.Prim qualified as Prim
import Core.Writes qualified as Writes
import Data.ByteString.Builder qualified as B
import Data.ByteString.Lazy qualified as BL
import Data.List qualified as List
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Name (Name)
import Data.Name qualified as Name
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text qualified as Text
import Data.Text.Encoding qualified as Text
import Gren.ModuleName qualified as ModuleName
import System.Environment qualified as Env
import System.IO.Unsafe (unsafePerformIO)

-- | The program's violations, each as one line naming the module and the
-- definition it is in.
check :: Map ModuleName.Canonical Core.Module -> [String]
check modules =
  let program = Program (globalsOf modules) (ctorsOf modules) (Writes.writtenParams (Map.elems modules))
   in concatMap (lintModule program) (Map.elems modules)

-- | The Core a pass made, checked when @GENG_CORE_LINT@ is set: unchanged,
-- or the build stops naming the pass and the first violations.
checked :: String -> Map ModuleName.Canonical Core.Module -> Map ModuleName.Canonical Core.Module
checked pass modules
  | not linting = modules
  | otherwise =
      case check modules of
        [] -> modules
        found ->
          error $
            "Core.Lint: after "
              ++ pass
              ++ ", "
              ++ show (length found)
              ++ " violation(s):\n"
              ++ unlines (take 20 found)

linting :: Bool
linting =
  unsafePerformIO (maybe False (not . null) <$> Env.lookupEnv "GENG_CORE_LINT")
{-# NOINLINE linting #-}

data Program = Program
  { _globals :: Set Core.QualName,
    _ctors :: Map Core.QualName Int,
    -- | Each global's parameters it writes in place ('Writes.writtenParams').
    _writes :: Map Core.QualName (Set Int)
  }

globalsOf :: Map ModuleName.Canonical Core.Module -> Set Core.QualName
globalsOf modules =
  Set.fromList $
    concat
      [ [Core.QualName home (Core._binderName (Core._bindBinder b)) | b <- Core._moduleDefs m]
          ++ [Core.QualName home (Core._binderName (Core._externBinder x)) | x <- Core._moduleExterns m]
      | (home, m) <- Map.toList modules
      ]

ctorsOf :: Map ModuleName.Canonical Core.Module -> Map Core.QualName Int
ctorsOf modules =
  Map.fromList
    [ (Core._ctorName c, length (Core._ctorFields c))
    | m <- Map.elems modules,
      d <- Core._moduleData m,
      c <- Core._dataCtors d
    ]

data Scope = Scope
  { _locals :: Set Name,
    _joins :: Set Name
  }

lintModule :: Program -> Core.Module -> [String]
lintModule program m =
  let home = Core._moduleName m
      names = map (Core._binderName . Core._bindBinder) (Core._moduleDefs m)
      twice = [n | (n : _ : _) <- List.group (List.sort names)]
      where_ def = show home ++ "." ++ Name.toChars def
   in [show home ++ ": the top-level name " ++ Name.toChars n ++ " is bound twice" | n <- twice]
        ++ concat
          [ map ((where_ (Core._binderName (Core._bindBinder b)) ++ ": ") ++) (expr program (Scope Set.empty Set.empty) (Core._bindValue b) ++ written (Core._bindValue b))
          | b <- Core._moduleDefs m
          ]
  where
    -- core's twins and their helpers read a node they have handed to an
    -- edit where the edit wrote nothing, which @Dict.geng@ argues (an
    -- update's help that answers the empty dictionary); everywhere else
    -- a read after a write is a pass's move (geng-lang @m3-floatin.md@ §FI16)
    written v
      | Core._moduleName m `elem` [ModuleName.dict, ModuleName.set] = []
      | otherwise = Writes.readsAfterWrite (_writes program) v

expr :: Program -> Scope -> Core.Expr -> [String]
expr program scope (Core.Expr value tipe _) =
  let go = expr program scope
   in case value of
        Core.EVar n
          | Set.member n (_locals scope) -> []
          | otherwise -> ["the variable " ++ Name.toChars n ++ " is not in scope"]
        Core.EGlobal q
          | Set.member q (_globals program) -> []
          | otherwise -> ["the global " ++ qual q ++ " is bound nowhere in the program"]
        Core.ELit _ -> []
        Core.ELam binders body ->
          let (problems, inner) = bindAll scope binders
           in problems ++ expr program inner body
        Core.EApp f args ->
          go f
            ++ concatMap go args
            ++ case parameters (Core._exprType f) of
              Just n
                | n < length args ->
                    ["a call gives " ++ show (length args) ++ " argument(s) to a function of " ++ show n]
              _ -> []
            ++ [ "a call's argument " ++ show i ++ " is " ++ shown argType ++ " where its parameter is " ++ shown param
               | (i, param, argType) <- zip3 [1 :: Int ..] (parameterTypes (Core._exprType f)) (map Core._exprType args),
                 clash param argType
               ]
        Core.ELet binds body ->
          let step (problems, s) (Core.Bind b v) =
                let (shadow, s') = bindAll s [b]
                 in (problems ++ expr program s v ++ shadow, s')
              (found, inner) = List.foldl' step ([], scope) binds
           in found ++ expr program inner body
        Core.ELetRec binds body ->
          let (problems, inner) = bindAll scope (map Core._bindBinder binds)
           in problems ++ concatMap (expr program inner . Core._bindValue) binds ++ expr program inner body
        Core.ECase scrutinee alts fallback ->
          go scrutinee
            ++ concatMap
              ( \(Core.Alt pattern body) ->
                  let (problems, inner) = bindAll scope (patternBinders pattern)
                   in patternArity program pattern ++ problems ++ expr program inner body
              )
              alts
            ++ maybe [] go fallback
        Core.ECtor q _ args ->
          concatMap go args
            ++ case Map.lookup q (_ctors program) of
              Just n | n /= length args -> ["the constructor " ++ qual q ++ " of " ++ show n ++ " field(s) is given " ++ show (length args)]
              Nothing -> ["the constructor " ++ qual q ++ " is declared nowhere in the program"]
              _ -> []
        Core.ERecord fields -> concatMap (go . snd) fields
        Core.EUpdate record fields _ -> go record ++ concatMap (go . snd) fields
        Core.EAccess record _ -> go record
        Core.EArray items -> concatMap go items
        Core.EPrim op args
          | Prim.primArity op /= length args ->
              concatMap go args ++ ["the primitive " ++ show (Prim.primName op) ++ " of " ++ show (Prim.primArity op) ++ " argument(s) is given " ++ show (length args)]
          | otherwise -> concatMap go args
        Core.EJoin binds body ->
          let names = map (Core._binderName . Core._bindBinder) binds
              shadow = [Name.toChars n ++ " shadows a binder in scope" | n <- names, Set.member n (_locals scope) || Set.member n (_joins scope)]
              inner = scope {_joins = Set.union (Set.fromList names) (_joins scope)}
              -- a join's parameters, a loop's (TailCall), take the names of
              -- the function's own, which the loop is entered with and
              -- which are not read in it again
              joinValue v =
                case Core._exprValue v of
                  Core.ELam params loop ->
                    expr program (inner {_locals = Set.union (Set.fromList (map Core._binderName params)) (_locals inner)}) loop
                  _ ->
                    expr program inner v
           in shadow ++ concatMap (joinValue . Core._bindValue) binds ++ expr program inner body
        Core.EJump j args
          | Set.member j (_joins scope) -> concatMap go args
          | otherwise -> concatMap go args ++ ["the jump to " ++ Name.toChars j ++ " names no join in scope"]
        Core.ETyLam _ body -> go body
        Core.ETyApp f _ -> go f
        Core.EWitLam binders body ->
          let (problems, inner) = bindAll scope binders
           in problems ++ expr program inner body
        Core.EWitApp f args -> go f ++ concatMap go args
        Core.ECrash _ -> const [] tipe

-- | Binders brought into scope, and each that shadows one already there.
bindAll :: Scope -> [Core.Binder] -> ([String], Scope)
bindAll scope bs =
  let names = map Core._binderName bs
      -- lowering names an argument pattern's binder by its position, @$0@,
      -- so a lambda taking a pattern inside another reuses the name: the
      -- outer is read only by the case at the top of its own lambda
      -- ("Core.Lower.Expression"), and is let be
      generated n = take 1 (Name.toChars n) == "$"
      shadow =
        [ Name.toChars n ++ " shadows a binder in scope"
        | n <- names,
          not (generated n),
          Set.member n (_locals scope) || Set.member n (_joins scope)
        ]
          ++ [Name.toChars n ++ " is bound twice in one place" | (n : _ : _) <- List.group (List.sort names)]
   in (shadow, scope {_locals = Set.union (Set.fromList names) (_locals scope)})

patternBinders :: Core.Pattern -> [Core.Binder]
patternBinders pattern =
  case pattern of
    Core.PVar b -> [b]
    Core.PWild -> []
    Core.PLit _ -> []
    Core.PCtor _ _ ps -> concatMap patternBinders ps
    Core.PRecord fields -> concatMap (patternBinders . snd) fields
    Core.PArray ps rest -> concatMap patternBinders ps ++ maybe [] pure rest
    Core.PAs b p -> b : patternBinders p

patternArity :: Program -> Core.Pattern -> [String]
patternArity program pattern =
  case pattern of
    Core.PCtor q _ ps ->
      concatMap (patternArity program) ps
        ++ case Map.lookup q (_ctors program) of
          Just n | n /= length ps -> ["a pattern matches " ++ show (length ps) ++ " field(s) of the constructor " ++ qual q ++ ", which has " ++ show n]
          _ -> []
    Core.PRecord fields -> concatMap (patternArity program . snd) fields
    Core.PArray ps _ -> concatMap (patternArity program) ps
    Core.PAs _ p -> patternArity program p
    _ -> []

-- | How many parameters a function type takes, through its quantifier.
shown :: Core.Type -> String
shown =
  Text.unpack . Text.decodeUtf8 . BL.toStrict . B.toLazyByteString . Pretty.typeToBuilder Pretty.defaultOptions

parameterTypes :: Core.Type -> [Core.Type]
parameterTypes t =
  case t of
    Core.TFun args _ -> args
    Core.TForall _ _ body -> parameterTypes body
    _ -> []

-- | Whether two types can be the same type for no choice of their variables:
-- two different type constructors, found only through constructors and
-- functions that match. Anything else, a variable, a record, a quantified
-- type, is taken to match.
clash :: Core.Type -> Core.Type -> Bool
clash a b =
  case (a, b) of
    (Core.TCon x xs, Core.TCon y ys)
      | shape x || shape y -> False
      | otherwise -> x /= y || (length xs == length ys && or (zipWith clash xs ys))
    (Core.TFun xs r, Core.TFun ys s) ->
      length xs == length ys && (or (zipWith clash xs ys) || clash r s)
    _ -> False

-- | One of `Core.Pass.Mono`'s representations (@Basics.$I4@, @$P@), which
-- stands for every type of that shape.
shape :: Core.QualName -> Bool
shape (Core.QualName home name) =
  home == ModuleName.basics && take 1 (Name.toChars name) == "$"

parameters :: Core.Type -> Maybe Int
parameters t =
  case t of
    Core.TFun args _ -> Just (length args)
    Core.TForall _ _ body -> parameters body
    _ -> Nothing

qual :: Core.QualName -> String
qual (Core.QualName home name) =
  show home ++ "." ++ Name.toChars name
