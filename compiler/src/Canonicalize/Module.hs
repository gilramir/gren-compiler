{-# OPTIONS_GHC -Wall #-}

module Canonicalize.Module
  ( canonicalize,
    importedInstances,
  )
where

import AST.Canonical qualified as Can
import AST.Utils.Type qualified as TypeUtils
import AST.Source qualified as Src
import Canonicalize.Derive qualified as Derive
import Canonicalize.Environment qualified as Env
import Canonicalize.Environment.Dups qualified as Dups
import Canonicalize.Environment.Foreign qualified as Foreign
import Canonicalize.Environment.Local qualified as Local
import Canonicalize.Expression qualified as Expr
import Canonicalize.Implicit qualified as Implicit
import Canonicalize.Instance qualified as Instance
import Canonicalize.Candidate qualified as Candidate
import Canonicalize.Measure qualified as Measure
import Canonicalize.Pattern qualified as Pattern
import Canonicalize.Type qualified as Type
import Control.Monad (foldM)
import Core.Extern qualified as Extern
import Core.Lower.Type qualified as LowerType
import Data.Char qualified as Char
import Data.Graph qualified as Graph
import Data.Index qualified as Index
import Data.List qualified as List
import Data.Utf8 qualified as Utf8
import Data.Map qualified as Map
import Data.Set qualified as Set
import Data.Maybe qualified as Maybe
import Data.Name qualified as Name
import Data.OneOrMore qualified as OneOrMore
import Gren.Interface qualified as I
import Gren.ModuleName qualified as ModuleName
import Gren.Package qualified as Pkg
import Gren.String qualified as ES
import Reporting.Annotation qualified as A
import Reporting.Error.Canonicalize qualified as Error
import Reporting.Result qualified as Result
import Reporting.Warning qualified as W
import Type.Class qualified as Class

-- RESULT

type Result i w a =
  Result.Result i w Error.Error a

-- MODULES

canonicalize :: Pkg.Name -> Map.Map ModuleName.Raw I.Interface -> Src.Module -> Result i [W.Warning] Can.Module
canonicalize pkg ifaces modul =
  case exposingEverything pkg ifaces modul of
    [] ->
      canonicalizeBody Set.empty pkg ifaces modul
    e : es ->
      List.foldl' (\acc err -> acc <* Result.throw err) (Result.throw e) es

-- EXPOSING EVERYTHING

-- | The refusals of a written @exposing (..)@, on the module's header and on
-- each import (geng-lang @releasing.md@ Dnene121, @syntax.md@ S6, S7).
--
-- The implicit imports are 'Src.Open' too, @Basics@ among them, and so is a
-- module with no header: neither was written, so neither is refused. A
-- written import is told apart by its exposing comments, which only the
-- parser fills in, and a written header by its name.
exposingEverything :: Pkg.Name -> Map.Map ModuleName.Raw I.Interface -> Src.Module -> [Error.Error]
exposingEverything pkg ifaces modul =
  let header =
        case (Src._name modul, Src._exports modul) of
          (Just (A.At _ name), A.At region Src.Open) ->
            [Error.ModuleExposesEverything region name (declaredNames modul)]
          _ ->
            []
      imports =
        [ openImportError pkg ifaces modul imp
        | (_, imp@(Src.Import _ _ Src.Open (Just _) _)) <- Src._imports modul
        ]
   in header ++ imports

-- | Everything the module declares, as an exposing list would name it: its
-- types and classes in the order written, its values in the order written,
-- then its operators. This is what @exposing (..)@ exposed.
declaredNames :: Src.Module -> [String]
declaredNames modul =
  let types =
        List.sortOn fst $
          [(order, Name.toChars n ++ "(..)") | (order, A.At _ (Src.Union (A.At _ n) _ _ _ _)) <- Src._unions modul]
            ++ [(order, Name.toChars n) | (order, A.At _ (Src.Alias (A.At _ n) _ _)) <- Src._aliases modul]
            ++ [(order, Name.toChars n) | (order, A.At _ (Src.Class (A.At _ n) _ _ _)) <- Src._classes modul]
      values =
        List.sortOn fst [(order, Name.toChars n) | (order, A.At _ (Src.Value (A.At _ n) _ _ _ _)) <- Src._values modul]
      ops =
        ["(" ++ Name.toChars op ++ ")" | A.At _ (Src.Infix op _ _ _) <- snd (Src._binops modul)]
   in map snd types ++ map snd values ++ ops

-- | The refusal of one written @import X exposing (..)@, with the list the
-- module needs in its place.
--
-- The list is found by asking the canonicalizer: the module is canonicalized
-- again with this import exposing only what has been found so far, and each
-- name it then cannot find, unqualified, that the import's interface does
-- expose is one the module uses. A failed lookup can stop an expression's
-- canonicalization before later names in it are looked up, so this repeats
-- until no new name turns up. It costs nothing on a module that compiles,
-- since it runs only on the way to an error.
openImportError :: Pkg.Name -> Map.Map ModuleName.Raw I.Interface -> Src.Module -> Src.Import -> Error.Error
openImportError pkg ifaces modul (Src.Import (A.At region name) maybeAlias _ _ _) =
  let alias = fmap fst maybeAlias
   in case Map.lookup name ifaces of
        Nothing ->
          Error.ImportExposesEverything region name alias []
        Just iface ->
          Error.ImportExposesEverything region name alias (renderNeeds (settle iface Set.empty (0 :: Int)))
  where
    -- A value shadows a method of the same name, so a module could use the
    -- import's @append@ where @Basics@' @Appendable@ has one too. Closed, the
    -- import's would give way to the method without a word, and the list would
    -- leave out a name the module uses (core's @Test.Array@ did, and its
    -- @pushLast@ test turned around). So those methods are hidden as well, and
    -- a use falls through to "not found". Every other clash is ambiguous, so
    -- this is the only name that could change its meaning quietly.
    settle iface@(I.Interface _ defs _ _ _ _ _ _ _) needs rounds =
      let closed = modul {Src._imports = map (close needs) (Src._imports modul)}
          found =
            case snd (Result.run (canonicalizeBody (Map.keysSet defs) pkg ifaces closed)) of
              Left errors -> Set.fromList (Maybe.mapMaybe (needOf iface) (OneOrMore.destruct (:) errors))
              Right _ -> Set.empty
       in if Set.isSubsetOf found needs || rounds >= 64
            then needs
            else settle iface (Set.union needs found) (rounds + 1)

    close needs entry@(comments, Src.Import (A.At r n) a Src.Open exposingComments@(Just _) ic) =
      if n == name
        then (comments, Src.Import (A.At r n) a (Src.Explicit (toExposed needs)) exposingComments ic)
        else entry
    close _ entry =
      entry

    needOf iface err =
      case err of
        Error.NotFoundVar _ Nothing n _ -> Foreign.needFor iface Foreign.LookVar n
        Error.NotFoundType _ Nothing n _ -> Foreign.needFor iface Foreign.LookType n
        Error.NotFoundVariant _ Nothing n _ -> Foreign.needFor iface Foreign.LookVariant n
        Error.NotFoundClass _ Nothing n _ -> Foreign.needFor iface Foreign.LookClass n
        Error.NotFoundBinop _ n _ -> Foreign.needFor iface Foreign.LookBinop n
        _ -> Nothing

-- | A type whose variants are needed is named with @(..)@, and then not
-- again without it.
settledNeeds :: Set.Set Foreign.Need -> [Foreign.Need]
settledNeeds needs =
  [ need
  | need <- Set.toList needs,
    case need of
      Foreign.NeedType t -> not (Set.member (Foreign.NeedTypeOpen t) needs)
      _ -> True
  ]

toExposed :: Set.Set Foreign.Need -> [Src.Exposed]
toExposed needs =
  map
    ( \need ->
        case need of
          Foreign.NeedValue n -> Src.Lower (A.At A.zero n)
          Foreign.NeedType n -> Src.Upper (A.At A.zero n) Src.Private
          Foreign.NeedTypeOpen n -> Src.Upper (A.At A.zero n) (Src.Public A.zero)
          Foreign.NeedClass n -> Src.Upper (A.At A.zero n) Src.Private
          Foreign.NeedOp n -> Src.Operator A.zero n
    )
    (settledNeeds needs)

-- | In the order @geng fmt@ puts an import's exposing list in, by character:
-- operators, then types and classes, then values. A suggestion copied in is
-- then already formatted.
renderNeeds :: Set.Set Foreign.Need -> [String]
renderNeeds needs =
  List.sort $
    map
      ( \need ->
          case need of
            Foreign.NeedType n -> Name.toChars n
            Foreign.NeedTypeOpen n -> Name.toChars n ++ "(..)"
            Foreign.NeedClass n -> Name.toChars n
            Foreign.NeedValue n -> Name.toChars n
            Foreign.NeedOp n -> "(" ++ Name.toChars n ++ ")"
      )
      (settledNeeds needs)

-- | The module's canonicalization. @hiddenMethods@ are left out of the methods
-- in scope, which only 'openImportError' asks for.
canonicalizeBody :: Set.Set Name.Name -> Pkg.Name -> Map.Map ModuleName.Raw I.Interface -> Src.Module -> Result i [W.Warning] Can.Module
canonicalizeBody hiddenMethods pkg ifaces modul@(Src.Module _ exports docs imports valuesWithSourceOrder classes instances unions _ (_, binops) _ _ capabilities inlines affines measuresWithSource candidates) =
  do
    checkClassesAreFirstParty pkg (fmap snd classes)
    checkInlinesAreCore pkg inlines

    let values = fmap snd valuesWithSourceOrder
    let measures = map fst measuresWithSource
    let home = ModuleName.Canonical pkg (Src.getName modul)
    let cbinops = Map.fromList (map canonicalizeBinop binops)

    (env, cunions, caliases, cclasses, (ctorRefinements, ctorElements)) <-
      Local.add modul
        . withOwnMeasures home measures values
        . (\e -> e {Env._methods = Map.withoutKeys (Env._methods e) hiddenMethods})
        =<< Foreign.createInitialEnv home ifaces (fmap snd imports)

    -- Each `meant`'s mark comes up the warning channel (geng-lang
    -- m4-refine-t1.md TO23) and is taken out here, from the values and the
    -- instances' methods.
    (cvalues, valueWarnings) <- Result.listen (canonicalizeValues env values)
    Measure.check
      home
      (\h n -> (h, n) `elem` Type.measures || Map.member (h, n) (Env._measures env))
      Type.operators
      (Set.fromList (map A.toValue measures))
      cvalues
    cexports <- canonicalizeExports values cunions caliases cclasses cbinops exports

    -- Derived instances first, so that a hand-written one for the same type and
    -- class is the duplicate: the author wrote that one, so the error can point
    -- at code they can see.
    derived <- deriveInstances home ifaces env cexports cunions (fmap snd unions)
    (written, instanceWarnings) <- Result.listen (Instance.canonicalizeInto pkg (importedInstances ifaces) env derived (fmap snd instances))
    let meant = List.sortOn (\(Can.Meant (A.Region (A.Position row col) _) _ _ _) -> (row, col)) [m | W.Meant m <- valueWarnings ++ instanceWarnings]

    -- Last, so that a written or `@derive`d instance is already in the map and
    -- the implicit rule can see that this type is spoken for (§G37).
    cinstances <-
      Implicit.add
        home
        (structuralClasses home ifaces cclasses)
        (boolUnion home ifaces cunions)
        (orderUnion home ifaces cunions)
        cexports
        cunions
        (Map.fromList [(name, region) | A.At region (Src.Union (A.At _ name) _ _ _ _) <- fmap snd unions])
        (importedInstances ifaces)
        written

    checkClosedClassesCovered home (fmap snd classes) cclasses cinstances
    Candidate.check home cexports candidates cvalues (concatMap (Map.elems . Can._in_methods) (Map.elems cinstances))

    return $ Can.Module home cexports docs cvalues cunions caliases cclasses cinstances cbinops (externBodies values) (Set.fromList (map A.toValue capabilities)) (Set.fromList (map A.toValue inlines)) (Set.fromList (map A.toValue affines)) ctorRefinements (Map.fromList [(A.toValue name, source) | (name, source) <- measuresWithSource]) meant (ctorDocs (fmap snd unions)) (Set.fromList (map A.toValue candidates)) ctorElements

-- | Each variant's doc comment, by its constructor's name, trimmed (geng-lang
-- @m4-refine-t1.md@ TO24).
ctorDocs :: [A.Located Src.Union] -> Map.Map Name.Name Name.Name
ctorDocs unions =
  Map.fromList
    [ (ctor, Name.fromChars (trim (Utf8.toChars (Utf8.fromSnippet snippet))))
    | A.At _ (Src.Union _ _ variants _ _) <- unions,
      (_, Just (Src.DocComment snippet), A.At _ ctor, _, _) <- variants
    ]
  where
    trim = List.dropWhileEnd Char.isSpace . List.dropWhile Char.isSpace

-- | This module's own measures, in the environment its predicates are read
-- in (geng-lang @m4-refine-t1.md@ TO14): each with whether its annotation
-- answers a 'Bool', read from the annotation as written, since its rules are
-- checked once its definition is canonical.
withOwnMeasures :: ModuleName.Canonical -> [A.Located Name.Name] -> [A.Located Src.Value] -> Env.Env -> Env.Env
withOwnMeasures home measures values env =
  let named = Set.fromList (map A.toValue measures)
      own =
        Map.fromList
          [ ((home, name), maybe (False, Nothing) (\(Src.Annotation _ tipe _) -> (writesBool tipe, measuredName tipe)) annotation)
            | A.At _ (Src.Value (A.At _ name) _ _ annotation _) <- values,
              Set.member name named
          ]
   in env {Env._measures = Map.union own (Env._measures env)}

-- | The name of the type a measure's annotation measures, as written: its
-- first argument's.
measuredName :: Src.Type -> Maybe Name.Name
measuredName (A.At _ tipe) =
  case tipe of
    Src.TLambda arg _ _ -> typeName arg
    Src.TParens inner _ -> measuredName inner
    _ -> Nothing
  where
    typeName (A.At _ t) =
      case t of
        Src.TType _ name _ -> Just name
        Src.TTypeQual _ _ name _ -> Just name
        Src.TParens inner _ -> typeName inner
        Src.TNamed _ _ inner _ -> typeName inner
        _ -> Nothing

-- | Whether a type as written answers a 'Bool': its last arrow's result.
writesBool :: Src.Type -> Bool
writesBool (A.At _ tipe) =
  case tipe of
    Src.TLambda _ result _ -> writesBool result
    Src.TParens inner _ -> writesBool inner
    Src.TNamed _ _ inner _ -> writesBool inner
    Src.TType _ name [] -> name == Name.bool
    Src.TTypeQual _ _ name [] -> name == Name.bool
    _ -> False

-- | Every member of a closed class this module declares has an instance here.
--
-- §I3's third rule, and §G43.3's lesson applied before it costs anything. A
-- closed class is two statements of the same fact: the membership table in
-- "Type.Class", which the unifier and `classes.md` §0's defaulting read, and
-- the instances `core` writes, which is where the methods actually are. Nothing
-- makes them agree, and the last pair of lists that said the same thing twice
-- came apart for a whole checkpoint.
--
-- The direction checked is the one that breaks a program: a member with no
-- instance is a type the unifier admits and the elaborator cannot find a
-- witness for, which is a `NO INSTANCE` at whatever unlucky call site reaches
-- it first. The other direction cannot happen — an instance whose head is not a
-- member would have to be written in `core`, and 'Type.Class.members' is the
-- list its author was reading.
checkClosedClassesCovered ::
  ModuleName.Canonical ->
  [A.Located Src.Class] ->
  Map.Map Name.Name Can.ClassDecl ->
  Map.Map Can.InstanceKey Can.Instance ->
  Result i w ()
checkClosedClassesCovered home classes cclasses cinstances =
  let regionOf name =
        Maybe.listToMaybe
          [region | A.At _ (Src.Class (A.At region declared) _ _ _) <- classes, declared == name]
      missing =
        [ (region, className, memberName)
        | (className, _) <- Map.toList cclasses,
          Just cls <- [Class.fromDeclared home className],
          Just region <- [regionOf className],
          (memberHome, memberName) <- Class.members cls,
          not (Map.member (Can.InstanceKey (Can.Class home className) memberHome memberName) cinstances)
        ]
   in case missing of
        [] -> Result.ok ()
        (region, className, memberName) : _ ->
          Result.throw (Error.ClosedClassMissingInstance region className memberName)

-- | The instances this module's imports make visible.
--
-- A plain union of what each import publishes, because each of those is
-- already the closure of its own imports (D122) — which is what makes an
-- instance environment assembled from direct imports the transitive one D114
-- asks for, with nothing in the build graph having to know about instances.
importedInstances :: Map.Map ModuleName.Raw I.Interface -> Map.Map Can.InstanceKey Can.InstanceHead
importedInstances ifaces =
  Map.unions (map I._instances (Map.elems ifaces))

-- CLASS DECLARATIONS

-- | `classes.md` §8.3's gate: only a first-party package may declare a class.
--
-- Not a temporary rejection like the two below it, but the restriction §8.4
-- decided M1b ships with, and it lifts when D10 opens rather than when the
-- next verb lands. Classes and instances are gated __together__ and always
-- will be: structural derivation is defined for `Eq`, `Ord` and `Inspect`
-- only, so a user class nobody may write an instance for has no instances at
-- all and is inert.
checkClassesAreFirstParty :: Pkg.Name -> [A.Located Src.Class] -> Result i w ()
checkClassesAreFirstParty pkg classes
  | Pkg.isFirstParty pkg = Result.ok ()
  | otherwise =
      case classes of
        [] ->
          Result.ok ()
        A.At region (Src.Class (A.At _ name) _ _ _) : _ ->
          Result.throw (Error.ClassDeclThirdParty region name)

-- | Only `core` writes `@inline` (D545), as only `core` writes `@prim`: it
-- tells the inliner to copy a body whatever its size, which is `core`'s
-- promise about its own few functions, not something a package can ask of every
-- program that depends on it.
checkInlinesAreCore :: Pkg.Name -> [A.Located Name.Name] -> Result i w ()
checkInlinesAreCore pkg inlines
  | pkg == Pkg.core = Result.ok ()
  | otherwise =
      case inlines of
        [] ->
          Result.ok ()
        A.At region name : _ ->
          Result.throw (Error.InlineOutsideCore region name)

-- | The instances `@derive` asks for (`classes.md` §2.1, §G25).
--
-- Three things are checked before anything is generated, and they are in this
-- order because each makes the next one meaningful: the type has to be
-- __abstract__, because a transparent one already derives and §8.1 calls
-- asking a redundancy error; a class named twice has one answer written twice;
-- and the class has to resolve, which is `Canonicalize.Type`'s lookup and
-- reports what it reports for a constraint.
deriveInstances ::
  ModuleName.Canonical ->
  Map.Map ModuleName.Raw I.Interface ->
  Env.Env ->
  Can.Exports ->
  Map.Map Name.Name Can.Union ->
  [A.Located Src.Union] ->
  Result i w (Map.Map Can.InstanceKey Can.Instance)
deriveInstances home ifaces env exports cunions unions =
  fmap fst . foldM (deriveOne home ifaces env exports cunions) (Map.empty, Set.empty) $
    [ (region, name, classes)
    | A.At region (Src.Union (A.At _ name) _ _ classes@(_ : _) _) <- unions
    ]

deriveOne ::
  ModuleName.Canonical ->
  Map.Map ModuleName.Raw I.Interface ->
  Env.Env ->
  Can.Exports ->
  Map.Map Name.Name Can.Union ->
  (Map.Map Can.InstanceKey Can.Instance, Set.Set Name.Name) ->
  (A.Region, Name.Name, [A.Located Name.Name]) ->
  Result i w (Map.Map Can.InstanceKey Can.Instance, Set.Set Name.Name)
deriveOne home ifaces env exports cunions sofar (_, typeName, classNames) =
  case Map.lookup typeName cunions of
    Nothing ->
      -- The union is in `cunions` by construction: both come from the same
      -- declarations, and a duplicate name was reported before this ran.
      Result.ok sofar
    Just union ->
      foldM (deriveClass home ifaces env exports cunions typeName union) sofar classNames

deriveClass ::
  ModuleName.Canonical ->
  Map.Map ModuleName.Raw I.Interface ->
  Env.Env ->
  Can.Exports ->
  Map.Map Name.Name Can.Union ->
  Name.Name ->
  Can.Union ->
  (Map.Map Can.InstanceKey Can.Instance, Set.Set Name.Name) ->
  A.Located Name.Name ->
  Result i w (Map.Map Can.InstanceKey Can.Instance, Set.Set Name.Name)
deriveClass home ifaces env exports cunions typeName union (sofar, taken) (A.At region className) =
  if not (Can.isAbstract exports typeName)
    then Result.throw (Error.DeriveOnTransparent region typeName className (Can.isExposed exports typeName))
    else do
      (cls, decl) <- Env.findClassDecl region env className
      let key = Can.InstanceKey cls home typeName
      if Map.member key sofar
        then Result.throw (Error.DeriveTwice region typeName className)
        else do
          let witness = Instance.witnessNameOf taken className typeName
          instance_ <-
            Derive.derive home (boolUnion home ifaces cunions) (orderUnion home ifaces cunions) region typeName union cls decl witness
          Result.ok (Map.insert key instance_ sofar, Set.insert witness taken)

-- | `Basics.Bool`, which a derived `eq` answers with, and `Basics.Order`,
-- which a derived `compare` answers with.
--
-- Read from the interface rather than from this module's environment, because
-- the generated code is not the author's and must not depend on what they
-- imported or shadowed. `Basics` is compiling itself in the one case the
-- interface is absent, and then its own declarations are where to look — which
-- they had to become with implicit derivation (§G37), because `Basics`'
-- transparent types derive too and `Order` is one of them.
boolUnion :: ModuleName.Canonical -> Map.Map ModuleName.Raw I.Interface -> Map.Map Name.Name Can.Union -> Can.Union
boolUnion =
  basicsUnion Name.bool

orderUnion :: ModuleName.Canonical -> Map.Map ModuleName.Raw I.Interface -> Map.Map Name.Name Can.Union -> Can.Union
orderUnion =
  basicsUnion Name.order

basicsUnion :: Name.Name -> ModuleName.Canonical -> Map.Map ModuleName.Raw I.Interface -> Map.Map Name.Name Can.Union -> Can.Union
basicsUnion name home ifaces localUnions =
  case I._unions <$> Map.lookup Name.basics ifaces of
    Just unions ->
      case Map.lookup name unions >>= I.toPublicUnion of
        Just union -> union
        Nothing -> emptyUnion
    Nothing ->
      if home == ModuleName.basics
        then Map.findWithDefault emptyUnion name localUnions
        else emptyUnion

-- | The stand-in when the union cannot be found at all, which nothing reaches:
-- `Basics` declares both and every other module imports `Basics`.
emptyUnion :: Can.Union
emptyUnion =
  Can.Union [] [] 0 Can.Enum

-- | The classes implicit derivation writes instances for, found the same way
-- `Bool` is and for the same reason.
--
-- Two of `classes.md` §2.1's three, because `Canonicalize.Derive` writes two:
-- `Inspect` joins them when it has a module to be declared in (§G24.3). A
-- class that is absent contributes nothing rather than failing, which is what
-- a `core` that removed one would do and is why this returns a list rather
-- than insisting on both.
structuralClasses ::
  ModuleName.Canonical ->
  Map.Map ModuleName.Raw I.Interface ->
  Map.Map Name.Name Can.ClassDecl ->
  [(Can.Class, Can.ClassDecl)]
structuralClasses home ifaces localClasses =
  [ (Can.Class classHome name, decl)
  | (classHome, moduleName, name) <-
      [ (ModuleName.basics, Name.basics, Name.eqClass),
        (ModuleName.basics, Name.basics, Name.ordClass),
        (ModuleName.inspect, Name.inspectModule, Name.inspectClass)
      ],
    Just decl <- [structuralClassDecl home ifaces localClasses moduleName name]
  ]

-- | One class, from the interface of the module that declares it.
--
-- `Eq` and `Ord` are `Basics`'s and every module imports `Basics`, so they are
-- always found. `Inspect` is its own module's (§G43) and is found only where
-- that module is imported — which is every module outside `core`, because it is
-- a default import, and inside `core` only the modules that ask. That is the
-- rule rather than an accident: `Inspect` names `String`, so everything
-- `String` imports is beneath it and cannot import back, and those types'
-- instances are written in `Inspect` itself.
structuralClassDecl ::
  ModuleName.Canonical ->
  Map.Map ModuleName.Raw I.Interface ->
  Map.Map Name.Name Can.ClassDecl ->
  Name.Name ->
  Name.Name ->
  Maybe Can.ClassDecl
structuralClassDecl home ifaces localClasses moduleName name =
  case I._classes <$> Map.lookup moduleName ifaces of
    Just classes ->
      Map.lookup name classes >>= I.toPublicClass
    Nothing ->
      if ModuleName._module home == moduleName
        then Map.lookup name localClasses
        else Nothing

-- CANONICALIZE BINOP

canonicalizeBinop :: A.Located Src.Infix -> (Name.Name, Can.Binop)
canonicalizeBinop (A.At _ (Src.Infix op associativity precedence func)) =
  (op, Can.Binop_ associativity precedence func)

-- DECLARATIONS / CYCLE DETECTION
--
-- There are two phases of cycle detection:
--
-- 1. Detect cycles using ALL dependencies => needed for type inference
-- 2. Detect cycles using DIRECT dependencies => nonterminating recursion
--

canonicalizeValues :: Env.Env -> [A.Located Src.Value] -> Result i [W.Warning] Can.Decls
canonicalizeValues env values =
  do
    nodes <- traverse (toNodeOne env) values
    detectCycles (Graph.stronglyConnComp nodes)

detectCycles :: [Graph.SCC NodeTwo] -> Result i w Can.Decls
detectCycles sccs =
  case sccs of
    [] ->
      Result.ok Can.SaveTheEnvironment
    scc : otherSccs ->
      case scc of
        Graph.AcyclicSCC (def, _, _) ->
          Can.Declare def <$> detectCycles otherSccs
        Graph.CyclicSCC subNodes ->
          do
            checked <- concat <$> traverse detectBadCycles (Graph.stronglyConnComp (map (throughCalls subNodes) subNodes))
            let defs = List.sortOn (asBefore subNodes) checked
            case defs of
              [] -> detectCycles otherSccs
              d : ds -> Can.DeclareRec d ds <$> detectCycles otherSccs

-- | Phase two's edges, within one group: what a definition reads while it
-- runs, which is the values it names outside a lambda and the functions of
-- the group it calls there with all their arguments, through @|>@ and @<|@
-- as well. A value made by calling a function runs that function's body, so
-- @a = f {}@ with @f _ = a + 1@ reads @a@ before it is made: accepted, it
-- printed 0 (geng-lang review-2026-11-21 P3). Stock Gren stops that shape
-- when the program loads, with a check its JavaScript generator writes and
-- the Core backends do not; this stops it here. A function only handed on,
-- @P.loop [] arrayStep@, is not called by the value that names it, and a
-- parser that names itself through one is no cycle.
throughCalls :: [NodeTwo] -> NodeTwo -> NodeTwo
throughCalls group (def, name, direct) =
  let arities = Map.fromList [(n, defArity d) | (d, n, _) <- group]
      isFunction n = maybe False (> 0) (Map.lookup n arities)
      called = [n | (n, given) <- appliedIn 0 (defBody def), Just arity <- [Map.lookup n arities], arity > 0, given >= arity]
   in (def, name, filter (not . isFunction) direct ++ called)

-- | The top-level names an expression calls outside a lambda, each with how
-- many arguments it is given there; @k@ is how many the expression itself is
-- applied to.
appliedIn :: Int -> Can.Expr -> [(Name.Name, Int)]
appliedIn k (Can.Expr _ _ expr) =
  let at0 = appliedIn 0
   in case expr of
        Can.VarTopLevel _ n -> [(n, k) | k > 0]
        Can.Call fn args -> appliedIn (k + length args) fn ++ concatMap at0 args
        Can.Binop _ (Can.OpValue home op) _ l r
          | home == ModuleName.basics && op == Name.fromChars "apR" -> at0 l ++ appliedIn (k + 1) r
          | home == ModuleName.basics && op == Name.fromChars "apL" -> appliedIn (k + 1) l ++ at0 r
          | otherwise -> (op, k + 2) : at0 l ++ at0 r
        Can.Binop _ _ _ l r -> at0 l ++ at0 r
        Can.Lambda ps body
          | k >= length ps -> at0 body
          | otherwise -> []
        Can.Annotated e _ -> appliedIn k e
        Can.Array es -> concatMap at0 es
        Can.Negate e -> at0 e
        Can.If branches final -> concatMap (\(c, b) -> at0 c ++ at0 b) branches ++ at0 final
        Can.Let d body -> letDef d ++ appliedIn k body
        Can.LetRec ds body -> concatMap letDef ds ++ appliedIn k body
        Can.LetDestruct _ e body -> at0 e ++ appliedIn k body
        Can.Case e branches -> at0 e ++ concatMap (\(Can.CaseBranch _ b) -> appliedIn k b) branches
        Can.Access e _ -> at0 e
        Can.Update e fields -> at0 e ++ concatMap (\(Can.FieldUpdate _ v) -> at0 v) (Map.elems fields)
        Can.Record fields -> concatMap at0 (Map.elems fields)
        _ -> []
  where
    -- a local function's body runs only when it is called
    letDef d = if defArity d > 0 then [] else appliedIn 0 (defBody d)

defArity :: Can.Def -> Int
defArity def =
  case def of
    Can.Def _ _ args _ -> length args
    Can.TypedDef _ _ args _ _ _ -> length args

defBody :: Can.Def -> Can.Expr
defBody def =
  case def of
    Can.Def _ _ _ body -> body
    Can.TypedDef _ _ _ body _ _ -> body

-- | Where a definition stood in its group before 'throughCalls' gave the
-- functions edges: the values after the values they name, the functions
-- unordered. The group keeps that order, which is the order a report naming
-- them, @main@'s for one, lists them, and the one the goldens were made in.
asBefore :: [NodeTwo] -> Can.Def -> Int
asBefore group =
  let before = Graph.flattenSCCs (Graph.stronglyConnComp [(n, n, if defArity d > 0 then [] else direct) | (d, n, direct) <- group])
   in \d -> length (takeWhile (/= A.toValue (extractDefName d)) before)

-- | A cycle through a value is refused; one of functions alone is recursion.
detectBadCycles :: Graph.SCC Can.Def -> Result i w [Can.Def]
detectBadCycles scc =
  case scc of
    Graph.AcyclicSCC def ->
      Result.ok [def]
    Graph.CyclicSCC [] ->
      error "The definition of Data.Graph.SCC should not allow empty CyclicSCC!"
    Graph.CyclicSCC defs ->
      case filter ((== 0) . defArity) defs of
        [] ->
          Result.ok defs
        value : _ ->
          let (A.At region name) = extractDefName value
              names = [A.toValue (extractDefName d) | d <- defs, A.toValue (extractDefName d) /= name]
           in Result.throw (Error.RecursiveDecl region name names)

extractDefName :: Can.Def -> A.Located Name.Name
extractDefName def =
  case def of
    Can.Def _ name _ _ -> name
    Can.TypedDef name _ _ _ _ _ -> name

-- DECLARATIONS / CYCLE DETECTION SETUP
--
-- toNodeOne and toNodeTwo set up nodes for the two cycle detection phases.
--

-- Phase one nodes track ALL dependencies.
-- This allows us to find cyclic values for type inference.
type NodeOne =
  (NodeTwo, Name.Name, [Name.Name])

-- Phase two nodes track DIRECT dependencies.
-- This allows us to detect cycles that definitely do not terminate.
type NodeTwo =
  (Can.Def, Name.Name, [Name.Name])

toNodeOne :: Env.Env -> A.Located Src.Value -> Result i [W.Warning] NodeOne
toNodeOne env (A.At _ (Src.Value aname@(A.At _ name) srcArgs body maybeType _)) =
  case maybeType of
    Nothing ->
      do
        (args, argBindings) <-
          Pattern.verify (Error.DPFuncArgs name) $
            traverse (Pattern.canonicalize env . snd) srcArgs

        newEnv <-
          Env.addLocals argBindings env

        (cbody, freeLocals) <-
          Expr.verifyBindings W.Pattern argBindings (Expr.canonicalize newEnv body)

        let def = Can.Def Can.unnumbered aname args cbody
        return
          ( toNodeTwo name srcArgs def freeLocals,
            name,
            Map.keys freeLocals
          )
    Just (Src.Annotation maybeContext srcType _)
      | A.At bodyRegion (Src.Extern impls Nothing) <- body ->
          do
            annotation@(Can.Forall freeVars tipe) <- Type.toAnnotation Error.InExtern env maybeContext srcType
            checkExtern aname impls tipe
            checkJsExtern aname impls tipe
            checkErlangExtern impls
            checkCExtern impls
            checkErlangVariables (Env._home env) aname impls tipe
            let canImpls = List.sortOn (\(Can.ExternImpl language _) -> language) (map canonicalImpl impls)
            let isPure = any (\(Src.ExternImpl p _ _) -> p) impls
            let cbody = Can.at bodyRegion (Can.VarExtern name canImpls isPure annotation)
            let def = Can.TypedDef aname freeVars [] cbody tipe []
            return (toNodeTwo name srcArgs def Map.empty, name, [])
    Just (Src.Annotation maybeContext srcType _) ->
      do
        signature <- Type.toSignature env name maybeContext srcType
        let Can.Forall freeVars tipe = Type._annotation signature
        let refinements = Type._refinements signature

        -- An extern with a Geng body (D222) is held to every rule a bodiless
        -- one is, and is then an ordinary definition of that body.
        -- 'externBodies' records that it is an extern as well.
        geng <-
          case body of
            A.At _ (Src.Extern impls (Just geng)) ->
              do
                checkExtern aname impls tipe
                checkJsExtern aname impls tipe
                checkErlangExtern impls
                checkCExtern impls
                checkErlangVariables (Env._home env) aname impls tipe
                return geng
            _ ->
              return body

        ((args, resultType), argBindings) <-
          Pattern.verify (Error.DPFuncArgs name) $
            Expr.gatherTypedArgs env name (fmap snd srcArgs) tipe Index.first []

        newEnv <-
          Env.addLocals argBindings (Type._bodyEnv signature)

        (cbody, freeLocals) <-
          Expr.verifyBindings W.Pattern argBindings (Expr.canonicalize newEnv geng)
        Type.checkBody signature cbody

        let def = Can.TypedDef aname freeVars args cbody resultType refinements
        return
          ( toNodeTwo name srcArgs def freeLocals,
            name,
            Map.keys freeLocals
          )

-- EXTERNS

-- | Every extern declaration with a Geng body, by name, with its
-- implementations sorted by language and whether it is pure (D222). The
-- definition itself is among the module's values; 'toNodeOne' has already
-- checked the rows.
externBodies :: [A.Located Src.Value] -> Map.Map Name.Name Can.ExternBody
externBodies values =
  Map.fromList
    [ ( name,
        Can.ExternBody
          (List.sortOn (\(Can.ExternImpl language _) -> language) (map canonicalImpl impls))
          (any (\(Src.ExternImpl p _ _) -> p) impls)
      )
    | A.At _ (Src.Value (A.At _ name) _ (A.At _ (Src.Extern impls (Just _))) _ _) <- values
    ]

-- | `ffi.md` F1 and D77, checked on a declaration's attributes and its type.
--
-- In the order an author would fix them: each attribute on its own (a language
-- in the table, with the names that language takes), then the attributes
-- against each other (one per language, and all of one purity), and last the
-- declared type, which must end in a `Task` unless the extern is pure (F1,
-- `syntax.md` S2).
checkExtern :: A.Located Name.Name -> [Src.ExternImpl] -> Can.Type -> Result i w ()
checkExtern (A.At nameRegion name) impls tipe =
  do
    mapM_ checkImpl impls
    _ <- foldM checkDuplicate Map.empty impls
    case impls of
      Src.ExternImpl isPure _ _ : rest
        | Just (Src.ExternImpl _ (A.At region _) _) <- List.find (\(Src.ExternImpl p _ _) -> p /= isPure) rest ->
            Result.throw (Error.ExternMixedPurity region name)
      Src.ExternImpl False _ _ : _
        | not (endsInTask tipe) ->
            Result.throw (Error.ExternNotTask nameRegion name tipe)
      _ ->
        Result.ok ()
  where
    checkImpl (Src.ExternImpl _ (A.At region language) names) =
      case lookup (Name.toChars language) externLanguages of
        Nothing ->
          Result.throw (Error.ExternUnknownLanguage region language)
        Just wanted
          | length names /= wanted ->
              Result.throw (Error.ExternNames region language wanted (length names))
          | otherwise ->
              Result.ok ()

    checkDuplicate seen (Src.ExternImpl _ (A.At region language) _) =
      case Map.lookup language seen of
        Just first -> Result.throw (Error.ExternDuplicateLanguage region language first)
        Nothing -> Result.ok (Map.insert language region seen)

-- | What a @js@ row asks of its names and of the declared type, once
-- 'checkExtern' has held (@m1b-extern.md@ §H13, D192, D198–D203).
--
-- The module names the file, @src/Ext/<Module>.js@, so it is a module name's
-- segment, which is also what the front end reads a file under @src@ as. The
-- function is looked up among that file's declarations, so it is a JavaScript
-- identifier. And the type has to be one the boundary can carry, which
-- "Core.Extern" decides for this check and for the wrapper the backend writes.
checkJsExtern :: A.Located Name.Name -> [Src.ExternImpl] -> Can.Type -> Result i w ()
checkJsExtern (A.At nameRegion name) impls tipe =
  case [names | Src.ExternImpl _ (A.At _ language) names <- impls, Name.toChars language == "js"] of
    [[A.At moduleRegion modul, A.At functionRegion function]] ->
      do
        let moduleChars = ES.toChars modul
        let functionChars = ES.toChars function
        if isModuleSegment moduleChars
          then Result.ok ()
          else Result.throw (Error.ExternJsModule moduleRegion moduleChars)
        if isIdentifier functionChars
          then Result.ok ()
          else Result.throw (Error.ExternJsFunction functionRegion functionChars)
        let isPure = any (\(Src.ExternImpl p _ _) -> p) impls
        case Extern.classify isPure (LowerType.lowerType tipe) of
          Right _ -> Result.ok ()
          Left problem -> Result.throw (Error.ExternDoesNotCross nameRegion name problem)
    _ ->
      Result.ok ()
  where
    isModuleSegment chars =
      case chars of
        first : rest -> Char.isAsciiUpper first && all isAsciiAlphaNum rest
        [] -> False

    isIdentifier chars =
      case chars of
        first : rest -> (Char.isAsciiUpper first || Char.isAsciiLower first || first == '_' || first == '$') && all (\c -> isAsciiAlphaNum c || c == '_' || c == '$') rest
        [] -> False

    isAsciiAlphaNum c =
      Char.isAsciiUpper c || Char.isAsciiLower c || Char.isDigit c

-- | What an @erlang@ row asks of its names, once 'checkExtern' has held
-- (@m2-beam.md@ §BM19.2, D387; @ffi.md@ F1).
--
-- Both are atoms written the way an Erlang author writes them, bare: a
-- lowercase letter, then letters, digits and @_@, and not a reserved word. The
-- module is also the name of its file, @src/Ext/<module>.erl@, which @erlc@
-- holds to the @-module@ attribute, so it may not have the @\@@ a bare atom
-- allows: every module the backend emits is @package\@Module@, and without it
-- an extern's module can never be one of them. The function may, as an atom.
-- | D421, as D422 leaves it: where an `erlang` row has Erlang hand Geng a
-- value at a type variable, that variable is one of three things.
--
--   * __A builder's__, when a function the row is handed answers it
--     (@Time.nowWith : (Int64 -> posix) -> Task x posix@). What arrives there
--     was made by Geng code, so it is believed, which is what D200 said.
--   * __One that appears nowhere else__, which is a @Task@'s failure variable
--     or the value of a row that never answers (@Task x Posix@,
--     @exitWithCodeExtern : Int -> Task x a@). No value can be right there,
--     so the backend hands the implementation a continuation that crashes.
--   * __Anything else, which only Erlang can supply__, and that is refused
--     here. An extern is never constrained (D422), so the row answers a
--     @Handle@ and the Geng function around it carries @Inbound@.
checkErlangVariables :: ModuleName.Canonical -> A.Located Name.Name -> [Src.ExternImpl] -> Can.Type -> Result i w ()
checkErlangVariables home (A.At nameRegion name) impls tipe
  | not (any (\(Src.ExternImpl _ (A.At _ language) _) -> Name.toChars language == "erlang") impls) =
      Result.ok ()
  -- `Inbound.check` is the one row no boundary reaches: the backend puts the
  -- check it generates at the reference's type in its place (D422, §EI23), and
  -- its own implementation only raises. Its variable is what makes it the
  -- instance at every type.
  | home == ModuleName.inbound && name == Name.inboundCheck =
      Result.ok ()
  -- `Migrate.check` is the same row for an upgrade (geng-lang
  -- `m2-beam-toptier.md` D458), replaced by the check the backend generates.
  | home == ModuleName.migrate && name == Name.migrateCheck =
      Result.ok ()
  | otherwise =
      let isPure = any (\(Src.ExternImpl p _ _) -> p) impls
          (args, result) = arrows tipe
          places = resultsOf isPure result
          produced = concatMap produces args
          counted = Map.fromListWith (+) [(v, 1 :: Int) | v <- allVars tipe]
          -- A `Task`'s failure or value, when the whole of it is a variable
          -- the row's arguments do not supply and nothing else in the row
          -- mentions, is the second kind: the implementation may call it, and
          -- the backend hands it a continuation that crashes when it does.
          -- Every other variable Erlang would hand a value at is refused,
          -- including one inside a structure and a pure row's result, since
          -- a pure row always answers.
          neverRight place =
            case (isPure, TypeUtils.iteratedDealias place) of
              (False, Can.TVar v) -> v `notElem` produced && Map.findWithDefault 0 v counted == 1
              _ -> False
          refused =
            [ v
            | place <- places,
              not (neverRight place),
              v <- inbound place,
              v `notElem` produced
            ]
       in case refused of
            v : _ -> Result.throw (Error.ExternErlangVariable nameRegion name v)
            [] -> Result.ok ()
  where
    -- The types Erlang hands Geng a value at: a pure row's result, and a
    -- `Task` row's failure and value.
    resultsOf isPure result
      | isPure = [result]
      | otherwise =
          case TypeUtils.iteratedDealias result of
            Can.TType _ _ [failure, value] -> [failure, value]
            _ -> []

    -- A value at this type comes into Geng. A function Erlang hands in is
    -- called by Geng, so its arguments go out and its result comes in.
    inbound tipe' =
      case TypeUtils.iteratedDealias tipe' of
        Can.TVar v -> [v]
        Can.TLambda _ r -> inbound r
        Can.TType _ _ as -> concatMap inbound as
        Can.TRecord fields _ -> concatMap (\(Can.FieldType _ t) -> inbound t) (Map.elems fields)
        Can.TAlias {} -> []

    -- The variables a row's argument hands Geng values of, which is what
    -- makes one D222's builder rather than Erlang's: the argument is the
    -- variable itself (@Bytes.hostEndianness : endianness -> endianness ->
    -- Task x endianness@, handed both answers), or a function the row calls
    -- answers it (@Time.nowWith : (Int64 -> posix) -> Task x posix@), or it
    -- is in something Geng built to hold values of it.
    --
    -- A parameter of another named type is not one of those: a
    -- @Server request reply@ is a handle, and no value of @reply@ crosses in
    -- it, which is why D416's call is refused and takes a constraint instead.
    produces tipe' =
      case TypeUtils.iteratedDealias tipe' of
        Can.TVar v -> [v]
        Can.TLambda _ r -> produces r
        Can.TRecord fields _ -> concatMap (\(Can.FieldType _ t) -> produces t) (Map.elems fields)
        Can.TType typeHome typeName as
          | holdsItsParameters typeHome typeName -> concatMap produces as
        _ -> []

    -- The types whose parameters are the values they hold, rather than a
    -- name for what a handle stands for.
    holdsItsParameters typeHome typeName =
      ModuleName._package typeHome == Pkg.core
        && Name.toChars typeName
          `elem` ["Array", "Maybe", "Result", "Dict", "Set"]

    allVars tipe' =
      case TypeUtils.iteratedDealias tipe' of
        Can.TVar v -> [v]
        Can.TLambda a r -> allVars a ++ allVars r
        Can.TType _ _ as -> concatMap allVars as
        Can.TRecord fields _ -> concatMap (\(Can.FieldType _ t) -> allVars t) (Map.elems fields)
        Can.TAlias {} -> []

    arrows tipe' =
      case TypeUtils.iteratedDealias tipe' of
        Can.TLambda a r -> let (as, final) = arrows r in (a : as, final)
        other -> ([], other)

checkErlangExtern :: [Src.ExternImpl] -> Result i w ()
checkErlangExtern impls =
  case [names | Src.ExternImpl _ (A.At _ language) names <- impls, Name.toChars language == "erlang"] of
    [[A.At moduleRegion modul, A.At functionRegion function]] ->
      do
        let moduleChars = ES.toChars modul
        let functionChars = ES.toChars function
        if isBareAtom (const False) moduleChars
          then Result.ok ()
          else Result.throw (Error.ExternErlangModule moduleRegion moduleChars)
        if isBareAtom (== '@') functionChars
          then Result.ok ()
          else Result.throw (Error.ExternErlangFunction functionRegion functionChars)
    _ ->
      Result.ok ()
  where
    isBareAtom also chars =
      case chars of
        first : rest ->
          Char.isAsciiLower first
            && all (\c -> Char.isAsciiUpper c || Char.isAsciiLower c || Char.isDigit c || c == '_' || also c) rest
            && chars `notElem` erlangReservedWords
        [] -> False

-- | What a @c@ row asks of its name: a C identifier, which is not a keyword.
-- The C backend writes it into @program.c@ and @geng_rows.h@ as it is
-- (@Geng.C.Low.Names@, @Geng.C.Print@), so anything else is C of the row's own
-- choosing written into the program's: a declaration, an attribute, a function
-- run before @main@ (a security review's T5). The @js@ and @erlang@ rows were
-- held to their languages' names already.
checkCExtern :: [Src.ExternImpl] -> Result i w ()
checkCExtern impls =
  case [names | Src.ExternImpl _ (A.At _ language) names <- impls, Name.toChars language == "c"] of
    [[A.At region symbol]] ->
      let chars = ES.toChars symbol
       in if isIdentifier chars && chars `notElem` cKeywords
            then Result.ok ()
            else Result.throw (Error.ExternCName region chars)
    _ ->
      Result.ok ()
  where
    isIdentifier chars =
      case chars of
        first : rest ->
          (Char.isAsciiUpper first || Char.isAsciiLower first || first == '_')
            && all (\c -> Char.isAsciiUpper c || Char.isAsciiLower c || Char.isDigit c || c == '_') rest
        [] -> False

-- | C23's keywords, and the older spellings it keeps.
cKeywords :: [String]
cKeywords =
  [ "alignas", "alignof", "auto", "bool", "break", "case", "char", "const", "constexpr", "continue",
    "default", "do", "double", "else", "enum", "extern", "false", "float", "for", "goto", "if", "inline",
    "int", "long", "nullptr", "register", "restrict", "return", "short", "signed", "sizeof", "static",
    "static_assert", "struct", "switch", "thread_local", "true", "typedef", "typeof", "typeof_unqual",
    "union", "unsigned", "void", "volatile", "while", "_Alignas", "_Alignof", "_Atomic", "_BitInt",
    "_Bool", "_Complex", "_Decimal128", "_Decimal32", "_Decimal64", "_Generic", "_Imaginary",
    "_Noreturn", "_Static_assert", "_Thread_local"
  ]

-- | Erlang's reserved words, which an atom may be only when it is quoted:
-- @Geng.Beam.Erl@'s list, with @else@, which OTP 27 reserves since it turned
-- @maybe@ on by default.
erlangReservedWords :: [String]
erlangReservedWords =
  [ "after", "and", "andalso", "band", "begin", "bnot", "bor", "bsl", "bsr",
    "bxor", "case", "catch", "cond", "div", "else", "end", "fun", "if", "let",
    "maybe", "not", "of", "or", "orelse", "receive", "rem", "try", "when", "xor"
  ]

-- | D77's table: the extern languages, and how many quoted names each takes.
externLanguages :: [(String, Int)]
externLanguages =
  [ ("js", 2),
    ("erlang", 2),
    ("c", 1)
  ]

-- | An attribute row after 'checkExtern' has held, so its language is one of
-- the table's three.
canonicalImpl :: Src.ExternImpl -> Can.ExternImpl
canonicalImpl (Src.ExternImpl _ (A.At _ language) names) =
  Can.ExternImpl
    ( case Name.toChars language of
        "erlang" -> Can.ExternErlang
        "c" -> Can.ExternC
        _ -> Can.ExternJs
    )
    (map A.toValue names)

-- | Whether a type, past its arguments and through its aliases, is a @Task@,
-- which both `Task.Task` and `Platform.Task` are aliases of. The type itself is
-- declared in the unexposed `Task.Internal` (@m1b-source.md@ §SO11), because
-- `Platform` — which declared it until close-out item 4 — and `Task` import each
-- other.
endsInTask :: Can.Type -> Bool
endsInTask tipe =
  case tipe of
    Can.TLambda _ result -> endsInTask result
    Can.TType home typeName _ -> home == ModuleName.taskInternal && typeName == Name.task
    Can.TAlias _ _ _ (Can.Holey _ aliased) -> endsInTask aliased
    Can.TAlias _ _ _ (Can.Filled _ aliased) -> endsInTask aliased
    _ -> False

toNodeTwo :: Name.Name -> [arg] -> Can.Def -> Expr.FreeLocals -> NodeTwo
toNodeTwo name args def freeLocals =
  case args of
    [] ->
      (def, name, Map.foldrWithKey addDirects [] freeLocals)
    _ ->
      (def, name, Map.foldrWithKey addDirects [] freeLocals)

addDirects :: Name.Name -> Expr.Uses -> [Name.Name] -> [Name.Name]
addDirects name (Expr.Uses directUses _) directDeps =
  if directUses > 0
    then name : directDeps
    else directDeps

-- CANONICALIZE EXPORTS

canonicalizeExports ::
  [A.Located Src.Value] ->
  Map.Map Name.Name union ->
  Map.Map Name.Name alias ->
  Map.Map Name.Name Can.ClassDecl ->
  Map.Map Name.Name binop ->
  A.Located Src.Exposing ->
  Result i w Can.Exports
canonicalizeExports values unions aliases classes binops (A.At region exposing) =
  case exposing of
    Src.Open ->
      Result.ok (Can.ExportEverything region)
    Src.Explicit exposeds ->
      do
        let names = Map.fromList (map valueToName values)
        infos <- traverse (checkExposed names unions aliases classes binops) exposeds
        Can.Export <$> Dups.detect Error.ExportDuplicate (Dups.unions infos)

valueToName :: A.Located Src.Value -> (Name.Name, ())
valueToName (A.At _ (Src.Value (A.At _ name) _ _ _ _)) =
  (name, ())

checkExposed ::
  Map.Map Name.Name value ->
  Map.Map Name.Name union ->
  Map.Map Name.Name alias ->
  Map.Map Name.Name Can.ClassDecl ->
  Map.Map Name.Name binop ->
  Src.Exposed ->
  Result i w (Dups.Dict (A.Located Can.Export))
checkExposed values unions aliases classes binops exposed =
  case exposed of
    Src.Lower (A.At region name) ->
      if Map.member name values
        then ok name region Can.ExportValue
        else case classOf name classes of
          Just className ->
            Result.throw (Error.ExportMethodByName region name className)
          Nothing ->
            Result.throw $
              Error.ExportNotFound region Error.BadVar name $
                Map.keys values
    Src.Operator region name ->
      if Map.member name binops
        then ok name region Can.ExportBinop
        else
          Result.throw $
            Error.ExportNotFound region Error.BadOp name $
              Map.keys binops
    Src.Upper (A.At region name) (Src.Public dotDotRegion) ->
      if Map.member name unions
        then ok name region Can.ExportUnionOpen
        else
          if Map.member name aliases
            then Result.throw $ Error.ExportOpenAlias dotDotRegion name
            else
              if Map.member name classes
                then Result.throw $ Error.ExportOpenClass dotDotRegion name
                else
                  Result.throw $
                    Error.ExportNotFound region Error.BadType name $
                      Map.keys unions ++ Map.keys aliases ++ Map.keys classes
    Src.Upper (A.At region name) Src.Private ->
      if Map.member name unions
        then ok name region Can.ExportUnionClosed
        else
          if Map.member name aliases
            then ok name region Can.ExportAlias
            else
              if Map.member name classes
                then ok name region Can.ExportClass
                else
                  Result.throw $
                    Error.ExportNotFound region Error.BadType name $
                      Map.keys unions ++ Map.keys aliases ++ Map.keys classes

-- | The class a method name belongs to, if it is a method at all.
--
-- @exposing (eq)@ where `eq` is a method is the mistake this exists for: a
-- method travels with its class (D121), so the fix is to name the class rather
-- than the method.
classOf :: Name.Name -> Map.Map Name.Name Can.ClassDecl -> Maybe Name.Name
classOf name classes =
  case [className | (className, Can.ClassDecl _ methods) <- Map.toList classes, Map.member name methods] of
    className : _ -> Just className
    [] -> Nothing

ok :: Name.Name -> A.Region -> Can.Export -> Result i w (Dups.Dict (A.Located Can.Export))
ok name region export =
  Result.ok $ Dups.one name region (A.At region export)
