{-# LANGUAGE OverloadedStrings #-}
{-# OPTIONS_GHC -Wall #-}

module Type.Type
  ( Constraint (..),
    LiteralSite (..),
    exists,
    Variable,
    FlatType (..),
    Closure (..),
    rowEnd,
    Type (..),
    Descriptor (Descriptor),
    Content (..),
    noRank,
    outermostRank,
    Mark,
    noMark,
    nextMark,
    (==>),
    int,
    float,
    numericName,
    char,
    string,
    bool,
    never,
    mkFlexVar,
    mkFlexNumber,
    mkFlexFractional,
    unnamedFlexVar,
    unnamedFlexSuper,
    nameToFlex,
    classesOf,
    nameToRigid,
    toAnnotation,
    toAnnotationAvoiding,
    rigidNames,
    toNodeTypes,
    toErrorType,
    toErrorTypePair,
  )
where

import AST.Canonical qualified as Can
import AST.Utils.Type qualified as Type
import Control.Monad (filterM, foldM)
import Control.Monad.State.Strict (StateT, liftIO)
import Control.Monad.State.Strict qualified as State
import Core.AST qualified as Core
import Data.Foldable (foldrM)
import Data.IORef (IORef, modifyIORef', newIORef, readIORef)
import Data.IntMap.Strict qualified as IntMap
import Data.List qualified as List
import Data.Map.Lazy qualified as MapLazy
import Data.Map.Strict qualified as Map
import Data.Name qualified as Name
import Data.Word (Word32)
import Gren.ModuleName qualified as ModuleName
import Reporting.Annotation qualified as A
import Reporting.Error.Type qualified as E
import Type.Class qualified as Class
import Type.Error qualified as ET
import Type.UnionFind qualified as UF

-- CONSTRAINTS

data Constraint
  = CTrue
  | CSaveTheEnvironment
  | CEqual A.Region E.Category Type (E.Expected Type)
  | CLocal A.Region Name.Name (E.Expected Type)
  | CForeign A.Region Name.Name Can.Annotation (E.Expected Type)
  | CPattern A.Region E.PCategory Type (E.PExpected Type)
  | -- | Record the type of one expression node, for the Core lowering.
    --
    -- It carries no obligation: the solver reads it and unifies nothing, so
    -- adding one cannot change what typechecks. That is deliberate — a
    -- constraint that recorded by allocating a variable at the current rank
    -- could change what generalization sees, and this pass has to be
    -- observationally invisible to inference (`docs/m1a-node-types.md`).
    CNode Can.NodeId A.Region Type
  | -- | Record a numeric literal's value and the type it was constrained
    -- against, for D63's range check (@syntax.md@ S5, @docs\/m1b-int.md@ §I20).
    --
    -- It carries no obligation either, for 'CNode'\'s reason: the solver reads
    -- it and unifies nothing. The check itself cannot run here — the type is
    -- not final until the solve is — so what this does is put the literal's
    -- /region/ next to the type the solver will resolve, which is the one
    -- thing a later pass cannot reconstruct. A pattern literal has no node id
    -- and no recorded type (§N9), so this is also the only way its width is
    -- knowable outside the lowering.
    CLiteral LiteralSite A.Region Integer Type
  | -- | A 'CLet' whose generalization keeps every class-constrained variable
    -- monomorphic: D157 (@classes.md@ §0.3). What it wraps is always the
    -- 'CLet' of one unannotated definition that takes no arguments. Such a
    -- variable is lowered to the enclosing rank instead of made generic, so a
    -- use site can still pin it and 'Type.Solve.defaultStuck' closes what none
    -- does.
    CRestrict Constraint
  | CAnd [Constraint]
  | CLet
      { _rigidVars :: [Variable],
        _flexVars :: [Variable],
        _header :: Map.Map Name.Name (A.Located Type),
        _headerCon :: Constraint,
        _bodyCon :: Constraint
      }

-- | Where a 'CLiteral' was written. A pattern's literal is checked for more
-- than its range: D172 refuses one whose type is not an integer type, because a
-- pattern is compared with the scrutinee by the backend's own equality and
-- there is no witness to do it through (@docs\/m1b-classes.md@ §G49).
data LiteralSite
  = InExpression
  | InPattern
  deriving (Eq)

exists :: [Variable] -> Constraint -> Constraint
exists flexVars constraint =
  CLet [] flexVars Map.empty constraint CTrue

-- TYPE PRIMITIVES

type Variable =
  UF.Point Descriptor

data FlatType
  = App1 ModuleName.Canonical Name.Name [Variable]
  | Fun1 Variable Variable
  | EmptyRecord1 Closure
  | Record1 (Map.Map Name.Name Variable) Variable

-- | Where a closed record came from, kept at the end of its row (geng-lang
-- @m4-refine-t1.md@ Dnene68). A record literal's is 'Born'; a record type
-- written out, in an annotation, a signature or a library's interface, is
-- 'Written'; a nominal alias's body, a record refined by an invariant or by
-- its fields' elements, is 'Refined' with the alias's name, and a record
-- whose row ends there is a value of the alias. A born record becomes the
-- alias where it meets one, which is where it is built as one; a written
-- one never does; and a born record copied out of a generalized definition
-- is written in the copy, since the literal it was is not where it meets
-- the alias.
data Closure
  = Born
  | Written
  | Refined ModuleName.Canonical Name.Name
  deriving (Eq, Ord, Show)

data Type
  = PlaceHolder Name.Name
  | AliasN ModuleName.Canonical Name.Name [(Name.Name, Type)] Type
  | VarN Variable
  | AppN ModuleName.Canonical Name.Name [Type]
  | FunN Type Type
  | EmptyRecordN Closure
  | RecordN (Map.Map Name.Name Type) Type

-- DESCRIPTORS

data Descriptor = Descriptor
  { _content :: Content,
    _rank :: Int,
    _mark :: Mark,
    _copy :: Maybe Variable
  }

data Content
  = FlexVar (Maybe Name.Name)
  | FlexSuper Class.Classes (Maybe Name.Name)
  | RigidVar Name.Name
  | RigidSuper Class.Classes Name.Name
  | Structure FlatType
  | Alias ModuleName.Canonical Name.Name [(Name.Name, Variable)] Variable
  | Error

makeDescriptor :: Content -> Descriptor
makeDescriptor content =
  Descriptor content noRank noMark Nothing

-- RANKS

noRank :: Int
noRank =
  0

outermostRank :: Int
outermostRank =
  1

-- MARKS

newtype Mark = Mark Word32
  deriving (Eq, Ord)

noMark :: Mark
noMark =
  Mark 2

occursMark :: Mark
occursMark =
  Mark 1

getVarNamesMark :: Mark
getVarNamesMark =
  Mark 0

nextMark :: Mark -> Mark
nextMark (Mark mark) =
  Mark (mark + 1)

-- FUNCTION TYPES

infixr 9 ==>

(==>) :: Type -> Type -> Type
(==>) =
  FunN

-- PRIMITIVE TYPES

int :: Type
int = AppN ModuleName.basics "Int" []

float :: Type
float = AppN ModuleName.basics "Float" []

-- | The @Basics@ type a literal's type resolved to, if it resolved to one.
--
-- 'Nothing' is a type variable — @f : Num a => a -> a@ saying @x + 1@ — which
-- is D149's registered hole. 'Core.Lower.Literal' gives such a literal the
-- @Int@ case, so the range check does too: the two answer the same question and
-- have to agree about it.
numericName :: Type -> IO (Maybe Name.Name)
numericName tipe =
  case tipe of
    AppN home name [] | home == ModuleName.basics -> return (Just name)
    AppN _ _ _ -> return Nothing
    AliasN _ _ _ real -> numericName real
    VarN var ->
      do
        (Descriptor content _ _ _) <- UF.get var
        case content of
          Structure (App1 home name []) | home == ModuleName.basics -> return (Just name)
          Alias _ _ _ real -> numericName (VarN real)
          _ -> return Nothing
    _ -> return Nothing

char :: Type
char = AppN ModuleName.char "Char" []

string :: Type
string = AppN ModuleName.string "String" []

bool :: Type
bool = AppN ModuleName.basics "Bool" []

never :: Type
never = AppN ModuleName.basics "Never" []

-- MAKE FLEX VARIABLES

mkFlexVar :: IO Variable
mkFlexVar =
  UF.fresh flexVarDescriptor

flexVarDescriptor :: Descriptor
flexVarDescriptor =
  makeDescriptor unnamedFlexVar

unnamedFlexVar :: Content
unnamedFlexVar =
  FlexVar Nothing

-- MAKE FLEX NUMBERS

mkFlexNumber :: IO Variable
mkFlexNumber =
  UF.fresh flexNumberDescriptor

flexNumberDescriptor :: Descriptor
flexNumberDescriptor =
  makeDescriptor (unnamedFlexSuper (Class.singleton Class.Num))

-- | What a __float literal__ is, as of D2 step 4: a variable constrained by
-- `Fractional` rather than the type `Float` outright.
--
-- Until `Float32` existed there was one fractional type and a literal could be
-- it. Now there are two, `1.5 : Float32` has to be writable, and `classes.md`
-- §0 already says what an unresolved one becomes — "a defaultable variable
-- becomes `Float` if `Fractional` is among its constraints" is a sentence about
-- exactly this variable, and it was written before the variable existed.
--
-- `Fractional` alone rather than `{Num, Fractional}`: nothing is lost, because
-- any arithmetic the literal takes part in unions `Num` in at the operator, and
-- D146 says the entailment may not be assumed anywhere else either.
mkFlexFractional :: IO Variable
mkFlexFractional =
  UF.fresh flexFractionalDescriptor

flexFractionalDescriptor :: Descriptor
flexFractionalDescriptor =
  makeDescriptor (unnamedFlexSuper (Class.singleton Class.Fractional))

unnamedFlexSuper :: Class.Classes -> Content
unnamedFlexSuper classes =
  FlexSuper classes Nothing

-- | The unifier's reading of a written context: the closed classes in it
-- (D135).
--
-- `Nothing` when there are none, which is a `FlexVar`/`RigidVar` rather than a
-- constrained one. An /open/ class in the list is not lost — it is
-- `Type.Resolve`'s, and this is the seam where D130's two mechanisms divide.
-- It lives here rather than in "Type.Class" only so that that module stays a
-- leaf `AST.Canonical` can import.
classesOf :: [Can.Class] -> Maybe Class.Classes
classesOf classes =
  Class.fromList [c | Can.Class home name <- classes, Just c <- [Class.fromDeclared home name]]

-- | A class the unifier knows, as the constraint an annotation writes.
toCanClass :: Class.Class -> Can.Class
toCanClass c =
  let (home, name) = Class.toDeclared c
   in Can.Class home name

-- MAKE NAMED VARIABLES

-- | A type variable an annotation binds, under the constraints it was written
-- with.
--
-- __The constraint list is the input, not the name__ (D135). Until verb 7 these
-- read `Class.fromName`, so `number` was a constrained variable and `a` was
-- not; a variable's name means nothing now and what makes it constrained is the
-- context beside the type. Only the closed classes reach here — an open one is
-- `Type.Resolve`'s and leaves the variable flexible, which is exactly D130.
nameToFlex :: Name.Name -> [Can.Class] -> IO Variable
nameToFlex name constraints =
  UF.fresh $
    makeDescriptor $
      maybe FlexVar FlexSuper (classesOf constraints) (Just name)

nameToRigid :: Name.Name -> [Can.Class] -> IO Variable
nameToRigid name constraints =
  UF.fresh $
    makeDescriptor $
      maybe RigidVar RigidSuper (classesOf constraints) name

-- TO TYPE ANNOTATION

toAnnotation :: Variable -> IO Can.Annotation
toAnnotation =
  toAnnotationAvoiding Map.empty

-- | 'toAnnotation', its names avoiding @avoid@: the rigid variables the
-- module's @let@ signatures name (review-2026-11-21 T2). An unannotated
-- definition's variables were named avoiding only its own type's names, and
-- a @let@ signature inside it keeps its author's, so @outer x z = let inner
-- : Eq a => a -> Bool …@ gave @outer@'s variable, whose name was the hint
-- @==@'s scheme lent it, and @inner@'s rigid one the name @a@; and
-- 'toNodeTypes', which keeps both, made them one: @inner "s"@'s @Eq String@
-- witness answered @x == z@ on arrays. A name invented here avoids them, and
-- so does a flexible variable's, which is only a hint; a rigid variable's
-- name is its author's and is kept.
toAnnotationAvoiding :: Map.Map Name.Name () -> Variable -> IO Can.Annotation
toAnnotationAvoiding avoid variable =
  do
    found <- getVarNames variable Map.empty
    let clashing = Map.toList (Map.intersection found avoid)
    renamed <- foldM (rehint avoid) (Map.difference found avoid) clashing
    let userNames = renamed
        others = Map.difference avoid userNames
    (tipe, NameState taken _ _ constrained _) <-
      State.runStateT (variableToCanType variable) ((makeNameState userNames) {_taken = Map.union (Map.map (const ()) userNames) others})
    let freeVars = Map.difference taken others
    -- A constrained variable comes back constrained (D135). `Basics` declares
    -- the closed classes now, so `Class.toDeclared` has a real name to point a
    -- `Can.Class` at, and an annotation the solver produced says what the
    -- solver knew — which is what closes §G21.3's unenforced promise for them:
    -- an importer's `srcTypeToVariable` reads the constraint back and the
    -- unifier demands it again.
    --
    -- An /open/ class is not here and cannot be: the solver never saw one.
    -- `Compile.withContexts` puts a written context back for that reason, and
    -- the two are consistent because a written closed constraint arrives here
    -- as a `FlexSuper`/`RigidSuper` and leaves as itself.
    let contextOf name =
          maybe [] (map toCanClass . Class.toList) (Map.lookup name constrained)
    return $ Can.Forall (Map.mapWithKey (\name _ -> contextOf name) freeVars) tipe

-- | Zonk a whole map of recorded node types at once, and say what each
-- variable in them is constrained by.
--
-- One shared 'NameState', not one per entry: 'variableToCanType' writes the
-- name it picks back into the variable, so a variable shared between two nodes
-- already comes out with the same name — but two *different* variables zonked
-- against two fresh name states would both be handed "a". Core needs a
-- lambda's binder type and its body's occurrence of it to agree, so the naming
-- has to be module-wide.
--
-- __Which names are kept and which are renamed__ is 'foundName''s to say.
-- The variables of the module's top-level annotations come first, because
-- 'toAnnotation' has already named them and published those names: the
-- elaborator matches an annotation's context against a node type by name
-- (§G33), so the two have to agree.
--
-- The classes come out with the types because this is the only walk that sees
-- every variable in the module — an annotation's walk sees one definition's —
-- and `classes.md` §0's rule has to be answerable for any of them once an
-- /open/ constraint can put a variable in front of it (§G33.2). They are the
-- flexible variables' only, by name, and none for a name two of them disagree
-- on ('_flexible'): a rigid variable of the same name is another variable.
toNodeTypes :: Mark -> [Variable] -> Map.Map Can.NodeId Type -> IO (Map.Map Can.NodeId Can.Type, Map.Map Can.NodeId Core.Type, Map.Map Name.Name Class.Classes)
toNodeTypes visited annotated types =
  do
    fromAnnotations <- foldrM (varNames visited (foundName True)) [] annotated
    found <- foldrM (collectTypeVarNames visited) fromAnnotations (Map.elems types)
    let (fixed, flexible) = List.partition _foundFixed found
        kept = Map.fromListWith (\_ old -> old) [(_foundName f, _foundVar f) | f <- fixed]
        rename taken (Found _ name var makeContent) = addName 0 name var makeContent taken
    userNames <- foldM rename kept flexible
    memo <- newIORef IntMap.empty
    (both, NameState _ _ _ _ defaultable) <-
      State.runStateT (traverse (typeToBoth memo) types) (makeNameState userNames)
    -- 'MapLazy.map' for the `Can.Type`s: each is left a thunk until something
    -- reads it, and only the nodes 'Type.Resolve' asks about ever are. An
    -- access @x.f@ on an n-field record has a row of the other n-1 fields of
    -- its own, so building every node's would be n² again.
    return (MapLazy.map _bothCan both, Map.map _bothCore both, Map.mapMaybe id defaultable)

-- | Each variable's two types, once: its `Can.Type` and the Core type
-- "Core.Lower.Type" would lower it to (geng-lang @m3-sweep.md@ §SW44, D743).
--
-- A node's type is a walk of its variable, and a module's nodes share their
-- variables' structure: an update of an n-field record has n nodes of that
-- record's type, a value n deep a node at each depth of it. Walked once per
-- node, that is n·s for types of size s, in time and in the copies kept. Kept
-- per union-find class, each variable is walked once and every node holding it
-- shares what it came to, so the cost is the solver's graph.
--
-- The Core type is built here, beside the `Can.Type`, because lowering each
-- node's `Can.Type` would walk it whole again; 'appOf', 'funOf' and 'recordOf'
-- are 'Core.Lower.Type.lowerType' one level at a time, over children already
-- lowered.
--
-- __All three fields are lazy__, and that is what keeps an access linear in
-- what it builds. @x.f@ on an n-field record leaves a row of the other n-1
-- fields, a variable of its own for each access. A record's fields are kept
-- as a list, '_bothRow', and a record built on a row reads the row's list:
-- neither the row's Core type nor its `Can.Type` is built unless a node has
-- the row as its type, so the table holds the records nodes have, not n rows
-- of n-1 fields.
data Both = Both
  { _bothCan :: Can.Type,
    _bothCore :: Core.Type,
    -- | A record's fields, alphabetical, and its row variable; 'Nothing' for
    -- anything else.
    _bothRow :: Maybe ([(Name.Name, Core.Type)], Maybe Name.Name),
    -- | A function's arguments and its result, collapsed (C3), the list
    -- sharing its tail with the result's own; 'Nothing' for anything else. An
    -- unannotated definition of n arguments has a variable for each suffix of
    -- its arrow, and a Core type for each would be n of up to n arguments.
    _bothFun :: Maybe ([Core.Type], Core.Type)
  }

type Memo = IORef (IntMap.IntMap Both)

-- | A recorded node's type, converted without going through
-- 'Type.Solve.typeToVariable'.
--
-- The round trip through a 'Variable' would allocate into a rank's pool, and
-- 'CNode' exists on the promise that recording a type cannot perturb
-- inference. Walking the structure directly keeps that promise: the only
-- variables touched are the ones the type already refers to.
typeToBoth :: Memo -> Type -> StateT NameState IO Both
typeToBoth memo tipe =
  case tipe of
    PlaceHolder name ->
      return (leaf name)
    VarN var ->
      variableToBoth memo var
    AliasN home name args real ->
      do
        canArgs <- traverse (traverse (fmap _bothCan . typeToBoth memo)) args
        aliasOf home name canArgs <$> typeToBoth memo real
    AppN home name args ->
      appOf home name <$> traverse (typeToBoth memo) args
    FunN a b ->
      funOf <$> typeToBoth memo a <*> typeToBoth memo b
    EmptyRecordN closure ->
      return (emptyRecordOf closure)
    RecordN fields ext ->
      recordOf <$> traverse (typeToBoth memo) fields <*> typeToBoth memo ext

variableToBoth :: Memo -> Variable -> StateT NameState IO Both
variableToBoth memo variable =
  do
    key <- liftIO $ UF.pointId variable
    known <- liftIO $ readIORef memo
    case IntMap.lookup key known of
      Just both ->
        return both
      Nothing ->
        do
          both <- variableToBothOnce memo variable
          liftIO $ modifyIORef' memo (IntMap.insert key both)
          return both

variableToBothOnce :: Memo -> Variable -> StateT NameState IO Both
variableToBothOnce memo variable =
  do
    (Descriptor content _ _ _) <- liftIO $ UF.get variable
    case content of
      Structure term ->
        case term of
          App1 home name args ->
            appOf home name <$> traverse (variableToBoth memo) args
          Fun1 a b ->
            funOf <$> variableToBoth memo a <*> variableToBoth memo b
          EmptyRecord1 closure ->
            return (emptyRecordOf closure)
          Record1 fields ext ->
            recordOf <$> traverse (variableToBoth memo) fields <*> variableToBoth memo ext
      Alias home name args realVariable ->
        do
          canArgs <- traverse (traverse (fmap _bothCan . variableToBoth memo)) args
          aliasOf home name canArgs <$> variableToBoth memo realVariable
      _ ->
        -- A variable: 'variableToCanType' names it, notes its classes, and
        -- answers a bare `Can.TVar`.
        do
          canType <- variableToCanType variable
          case canType of
            Can.TVar name -> return (leaf name)
            _ -> error "Type.Type.variableToBoth: a variable that is not a TVar"

leaf :: Name.Name -> Both
leaf name =
  Both (Can.TVar name) (Core.TVar name) Nothing Nothing

-- | An alias is its real type in Core, which has none (C2).
aliasOf :: ModuleName.Canonical -> Name.Name -> [(Name.Name, Can.Type)] -> Both -> Both
aliasOf home name canArgs real =
  real
    { _bothCan = Can.TAlias home name canArgs (Can.Filled (Core.recordAlias (_bothCore real) == Just (Core.QualName home name)) (_bothCan real)),
      -- A closed record written as an alias carries the alias (geng-lang
      -- @m4-refine-t1.md@ TO31, Dnene67); an alias of an alias keeps the
      -- inner one's.
      _bothCore =
        case _bothCore real of
          Core.TRecord fields Nothing | Core.recordAlias (_bothCore real) == Nothing -> Core.namedRecord (Core.QualName home name) fields
          other -> other
    }

appOf :: ModuleName.Canonical -> Name.Name -> [Both] -> Both
appOf home name args =
  Both
    (Can.TType home name (map _bothCan args))
    (Core.TCon (Core.QualName home name) (map _bothCore args))
    Nothing
    Nothing

-- | An arrow, collapsed maximally (C3), as 'Core.Lower.Type.lowerType' does:
-- a function whose result is a function has one argument list.
funOf :: Both -> Both -> Both
funOf a b =
  Both
    (Can.TLambda (_bothCan a) (_bothCan b))
    (Core.TFun args result)
    Nothing
    (Just (args, result))
  where
    (args, result) =
      case _bothFun b of
        Just (more, final) -> (_bothCore a : more, final)
        Nothing -> ([_bothCore a], _bothCore b)

emptyRecord :: Both
emptyRecord =
  Both (Can.TRecord Map.empty Nothing) (Core.TRecord [] Nothing) (Just ([], Nothing)) Nothing

-- | The end of a closed record's row: a nominal alias's carries the alias,
-- which 'recordOf' names the record by.
emptyRecordOf :: Closure -> Both
emptyRecordOf closure =
  case closure of
    Refined home name ->
      emptyRecord {_bothCore = Core.namedRecord (Core.QualName home name) []}
    _ ->
      emptyRecord

-- | A record and its extension, merged as 'termToCanType' merges them, with
-- the fields alphabetical in Core (C2). A field of the extension wins, as
-- 'Map.union' has it on the `Can` side.
recordOf :: Map.Map Name.Name Both -> Both -> Both
recordOf fields ext =
  Both
    ( let canFields = MapLazy.map (Can.FieldType 0 . _bothCan) fields
       in case Type.iteratedDealias (_bothCan ext) of
            Can.TRecord subFields subExt -> Can.TRecord (Map.union subFields canFields) subExt
            Can.TVar name -> Can.TRecord canFields (Just name)
            _ -> error "Used toNodeTypes on a record type that is not well-formed"
    )
    ( case (row, Core.recordAlias (_bothCore ext)) of
        (Nothing, Just alias) -> Core.namedRecord alias merged
        _ -> Core.TRecord merged row
    )
    (Just (merged, row))
    Nothing
  where
    own = [(name, _bothCore both) | (name, both) <- Map.toAscList fields]
    (merged, row) =
      case _bothRow ext of
        Just (subFields, subRow) -> (mergeFields subFields own, subRow)
        Nothing ->
          case _bothCore ext of
            Core.TVar name -> (own, Just name)
            _ -> error "Used toNodeTypes on a record type that is not well-formed"

-- | Two alphabetical field lists as one, the first's field kept where both
-- have it.
mergeFields :: [(Name.Name, a)] -> [(Name.Name, a)] -> [(Name.Name, a)]
mergeFields xs [] = xs
mergeFields [] ys = ys
mergeFields xs@(x : xt) ys@(y : yt) =
  case compare (fst x) (fst y) of
    LT -> x : mergeFields xt ys
    GT -> y : mergeFields xs yt
    EQ -> x : mergeFields xt yt

collectTypeVarNames :: Mark -> Type -> [Found] -> IO [Found]
collectTypeVarNames visited tipe taken =
  let recurse = collectTypeVarNames visited
   in case tipe of
        PlaceHolder _ -> return taken
        VarN var -> varNames visited (foundName False) var taken
        AliasN _ _ args real ->
          recurse real =<< foldrM recurse taken (map snd args)
        AppN _ _ args -> foldrM recurse taken args
        FunN a b -> recurse b =<< recurse a taken
        EmptyRecordN _ -> return taken
        RecordN fields ext ->
          recurse ext =<< foldrM recurse taken (Map.elems fields)

variableToCanType :: Variable -> StateT NameState IO Can.Type
variableToCanType variable =
  do
    (Descriptor content _ _ _) <- liftIO $ UF.get variable
    case content of
      Structure term ->
        termToCanType term
      FlexVar maybeName ->
        case maybeName of
          Just name ->
            return (Can.TVar name)
          Nothing ->
            do
              name <- getFreshVarName
              liftIO $ UF.modify variable (\desc -> desc {_content = FlexVar (Just name)})
              return (Can.TVar name)
      FlexSuper super maybeName ->
        case maybeName of
          Just name ->
            do
              noteClasses name super
              noteFlexible name super
              return (Can.TVar name)
          Nothing ->
            do
              name <- getFreshSuperName super
              liftIO $ UF.modify variable (\desc -> desc {_content = FlexSuper super (Just name)})
              noteClasses name super
              noteFlexible name super
              return (Can.TVar name)
      RigidVar name ->
        return (Can.TVar name)
      RigidSuper super name ->
        do
          noteClasses name super
          return (Can.TVar name)
      Alias home name args realVariable ->
        do
          canArgs <- traverse (traverse variableToCanType) args
          canType <- variableToCanType realVariable
          nominal <- liftIO (isRefined <$> rowEnd realVariable)
          return $
            case canType of
              -- the record's own row end already names it
              Can.TAlias h n _ inner | h == home && n == name -> Can.TAlias home name canArgs inner
              _ -> Can.TAlias home name canArgs (Can.Filled nominal canType)
      Error ->
        error "cannot handle Error types in variableToCanType"

termToCanType :: FlatType -> StateT NameState IO Can.Type
termToCanType term =
  case term of
    App1 home name args ->
      Can.TType home name <$> traverse variableToCanType args
    Fun1 a b ->
      Can.TLambda
        <$> variableToCanType a
        <*> variableToCanType b
    EmptyRecord1 _ ->
      return $ Can.TRecord Map.empty Nothing
    Record1 fields extension ->
      do
        canFields <- traverse fieldToCanType fields
        canExt <- Type.iteratedDealias <$> variableToCanType extension
        end <- liftIO (rowEnd extension)
        let record =
              case canExt of
                Can.TRecord subFields subExt ->
                  Can.TRecord (Map.union subFields canFields) subExt
                Can.TVar name ->
                  Can.TRecord canFields (Just name)
                _ ->
                  error "Used toAnnotation on a type that is not well-formed"
        return $
          -- a record whose row ends in a nominal alias is that alias's value,
          -- and an interface says so (Dnene68)
          case end of
            Just (Refined home name) -> Can.TAlias home name [] (Can.Filled True record)
            _ -> record

fieldToCanType :: Variable -> StateT NameState IO Can.FieldType
fieldToCanType variable =
  do
    tipe <- variableToCanType variable
    return (Can.FieldType 0 tipe)

-- TO ERROR TYPE

toErrorType :: Variable -> IO ET.Type
toErrorType variable =
  do
    userNames <- getVarNames variable Map.empty
    State.evalStateT (variableToErrorType variable) (makeNameState userNames)

-- | The two sides of a mismatch, named against __one__ state.
--
-- Same reason 'toNodeTypes' shares one: a name this invents for a variable
-- nobody named has to avoid every name in the message, and two independent
-- states each avoid only their own half. The result is a report that says
-- "this is a `number`, but I need a `number`" — which is what
-- `corpus/reject/method-at-a-numeric-variable` produced the day `number`
-- stopped being reserved and became a name a program may bind
-- (`docs/m1b-classes.md` §G32).
--
-- Reachable before D135 too, with an ordinary @a@ on one side and an invented
-- @a@ on the other. What changed is how easy it is to reach.
toErrorTypePair :: Variable -> Variable -> IO (ET.Type, ET.Type)
toErrorTypePair v1 v2 =
  do
    userNames <- getVarNames v2 =<< getVarNames v1 Map.empty
    State.evalStateT
      ((,) <$> variableToErrorType v1 <*> variableToErrorType v2)
      (makeNameState userNames)

variableToErrorType :: Variable -> StateT NameState IO ET.Type
variableToErrorType variable =
  do
    descriptor <- liftIO $ UF.get variable
    let mark = _mark descriptor
    if mark == occursMark
      then return ET.Infinite
      else do
        liftIO $ UF.modify variable (\desc -> desc {_mark = occursMark})
        errType <- contentToErrorType variable (_content descriptor)
        liftIO $ UF.modify variable (\desc -> desc {_mark = mark})
        return errType

contentToErrorType :: Variable -> Content -> StateT NameState IO ET.Type
contentToErrorType variable content =
  case content of
    Structure term ->
      termToErrorType term
    FlexVar maybeName ->
      case maybeName of
        Just name ->
          return (ET.FlexVar name)
        Nothing ->
          do
            name <- getFreshVarName
            liftIO $ UF.modify variable (\desc -> desc {_content = FlexVar (Just name)})
            return (ET.FlexVar name)
    FlexSuper super maybeName ->
      case maybeName of
        Just name ->
          return (ET.FlexSuper (classesToSuper super) name)
        Nothing ->
          do
            name <- getFreshSuperName super
            liftIO $ UF.modify variable (\desc -> desc {_content = FlexSuper super (Just name)})
            return (ET.FlexSuper (classesToSuper super) name)
    RigidVar name ->
      return (ET.RigidVar name)
    RigidSuper super name ->
      return (ET.RigidSuper (classesToSuper super) name)
    Alias home name args realVariable ->
      do
        errArgs <- traverse (traverse variableToErrorType) args
        errType <- variableToErrorType realVariable
        return (ET.Alias home name errArgs errType)
    Error ->
      return ET.Error

-- | The classes, for the error layer to name.
--
-- It was the four magic names once — `number`, `comparable`, `appendable`,
-- `compappend` — and after D135 a single `ET.Number` for every set, so the hints
-- said "only Int and Float work as numbers" of `Int64` and "the `Num`
-- constraint" of an `Integral a =>`. It carries the set now (the review of
-- 2026-11-21, T8). Rendering a constraint in an error type is D12's
-- (`docs/m1b-classes.md` §G32.6).
classesToSuper :: Class.Classes -> ET.Super
classesToSuper classes =
  ET.Super (Class.toList classes)

termToErrorType :: FlatType -> StateT NameState IO ET.Type
termToErrorType term =
  case term of
    App1 home name args ->
      ET.Type home name <$> traverse variableToErrorType args
    Fun1 a b ->
      do
        arg <- variableToErrorType a
        result <- variableToErrorType b
        return $
          case result of
            ET.Lambda arg1 arg2 others ->
              ET.Lambda arg arg1 (arg2 : others)
            _ ->
              ET.Lambda arg result []
    EmptyRecord1 _ ->
      return $ ET.Record Map.empty ET.Closed
    Record1 fields extension ->
      do
        errFields <- traverse variableToErrorType fields
        errExt <- ET.iteratedDealias <$> variableToErrorType extension
        end <- liftIO (rowEnd extension)
        let record =
              case errExt of
                ET.Record subFields subExt ->
                  ET.Record (Map.union subFields errFields) subExt
                ET.FlexVar ext ->
                  ET.Record errFields (ET.FlexOpen ext)
                ET.RigidVar ext ->
                  ET.Record errFields (ET.RigidOpen ext)
                ET.FlexSuper _ ext ->
                  ET.Record errFields (ET.FlexOpen ext)
                ET.RigidSuper _ ext ->
                  ET.Record errFields (ET.RigidOpen ext)
                -- A row that ended in something no record can end in: a type
                -- variable that is both a record's row and a field's type, as
                -- in `{ a | a : a }`, met a `String` (compiler#106). The type
                -- is in error already, and this is only how it is shown: the
                -- fields the record has, closed. It was an `error` that ended
                -- the compiler while it wrote the report.
                _ ->
                  ET.Record errFields ET.Closed
        return $
          case end of
            Just (Refined home name) -> ET.Alias home name [] record
            _ -> record

-- MANAGE FRESH VARIABLE NAMES

data NameState = NameState
  { _taken :: Map.Map Name.Name (),
    _normals :: Int,
    _numbers :: Int,
    -- | The classes each variable the walk met is constrained by (D135).
    --
    -- Collected on the way through rather than read back off the type, because
    -- by the time there is a `Can.Type` the variable is a bare `Can.TVar` and
    -- the constraint is gone. `Can.FreeVars` wants exactly this map.
    _constrained :: Map.Map Name.Name Class.Classes,
    -- | The classes of the __flexible__ variables the walk met, by name, and
    -- 'Nothing' for a name two of them with different classes share: what
    -- §0's defaulting may read (geng-lang review-2026-11-21 T3).
    --
    -- '_constrained' unites every variable of a name, and a module's
    -- variables share names: a signature's rigid @(Num a, Eq a) => a@ lent
    -- its @Num@ to an unannotated @cmp = (==)@'s @a@, which was then closed
    -- at @Int@ though it is used at arrays and strings. A rigid variable is
    -- never defaulted, so it has no say here; two flexible ones that differ
    -- give their name no default, and each is ambiguous as it would be alone
    -- or is closed by the solver's own defaulting.
    _flexible :: Map.Map Name.Name (Maybe Class.Classes)
  }

makeNameState :: Map.Map Name.Name Variable -> NameState
makeNameState taken =
  NameState (Map.map (const ()) taken) 0 0 Map.empty Map.empty

noteFlexible :: (Monad m) => Name.Name -> Class.Classes -> StateT NameState m ()
noteFlexible name classes =
  State.modify $ \state ->
    let agree new old = if new == old then old else Nothing
     in state {_flexible = Map.insertWith agree name (Just classes) (_flexible state)}

noteClasses :: (Monad m) => Name.Name -> Class.Classes -> StateT NameState m ()
noteClasses name classes =
  State.modify $ \state ->
    state {_constrained = Map.insertWith Class.union name classes (_constrained state)}

-- FRESH VAR NAMES

getFreshVarName :: (Monad m) => StateT NameState m Name.Name
getFreshVarName =
  do
    index <- State.gets _normals
    taken <- State.gets _taken
    let (name, newIndex, newTaken) = getFreshVarNameHelp index taken
    State.modify $ \state -> state {_taken = newTaken, _normals = newIndex}
    return name

getFreshVarNameHelp :: Int -> Map.Map Name.Name () -> (Name.Name, Int, Map.Map Name.Name ())
getFreshVarNameHelp index taken =
  let name =
        Name.fromTypeVariableScheme index
   in if Map.member name taken
        then getFreshVarNameHelp (index + 1) taken
        else (name, index + 1, Map.insert name () taken)

-- FRESH SUPER NAMES

-- | The name an /unnamed/ constrained variable is shown under.
--
-- It is invented, not read: a literal's type is a variable nobody named, and
-- `number` is the friendliest thing to call it. That it is now a name a program
-- may also bind is exactly why 'toErrorTypePair' exists — two independent name
-- states could hand the same one to two different variables in one message
-- (`docs/m1b-classes.md` §G32.6).
getFreshSuperName :: (Monad m) => Class.Classes -> StateT NameState m Name.Name
getFreshSuperName _ =
  getFreshSuper "number" _numbers (\index state -> state {_numbers = index})

getFreshSuper :: (Monad m) => Name.Name -> (NameState -> Int) -> (Int -> NameState -> NameState) -> StateT NameState m Name.Name
getFreshSuper prefix getter setter =
  do
    index <- State.gets getter
    taken <- State.gets _taken
    let (name, newIndex, newTaken) = getFreshSuperHelp prefix index taken
    State.modify (\state -> setter newIndex state {_taken = newTaken})
    return name

getFreshSuperHelp :: Name.Name -> Int -> Map.Map Name.Name () -> (Name.Name, Int, Map.Map Name.Name ())
getFreshSuperHelp prefix index taken =
  let name =
        Name.fromTypeVariable prefix index
   in if Map.member name taken
        then getFreshSuperHelp prefix (index + 1) taken
        else (name, index + 1, Map.insert name () taken)

-- GET ALL VARIABLE NAMES

getVarNames :: Variable -> Map.Map Name.Name Variable -> IO (Map.Map Name.Name Variable)
getVarNames =
  varNames getVarNamesMark (addName 0)

-- | A variable whose name is in @avoid@: kept if it is rigid, and otherwise,
-- its name only a hint, given the first of @name1@, @name2@, … that neither
-- @avoid@ nor @taken@ holds.
rehint :: Map.Map Name.Name () -> Map.Map Name.Name Variable -> (Name.Name, Variable) -> IO (Map.Map Name.Name Variable)
rehint avoid taken (name, var) =
  do
    (Descriptor content _ _ _) <- UF.get var
    case content of
      RigidVar _ -> return (Map.insert name var taken)
      RigidSuper _ _ -> return (Map.insert name var taken)
      FlexVar _ -> pick (FlexVar . Just)
      FlexSuper super _ -> pick (FlexSuper super . Just)
      _ -> return (Map.insert name var taken)
  where
    pick makeContent =
      let free i =
            let candidate = Name.fromTypeVariable name i
             in if Map.member candidate avoid || Map.member candidate taken then free (i + 1) else candidate
          fresh = free 1
       in do
            UF.modify var $ \(Descriptor _ rank mark copy) -> Descriptor (makeContent fresh) rank mark copy
            return (Map.insert fresh var taken)

-- | The names of the rigid variables the node types reach and no top-level
-- type does: those a @let@ signature introduces, which
-- 'toAnnotationAvoiding' keeps its invented names clear of. A top-level
-- annotation's own variables are walked first, under the same mark, so they
-- are passed over: an unannotated definition's names move only in a module
-- with such a signature. @visited@ is a mark no other walk of these
-- variables uses.
rigidNames :: Mark -> [Variable] -> [Type] -> IO (Map.Map Name.Name ())
rigidNames visited tops types =
  do
    _ <- foldrM (varNames visited (\_ _ _ acc -> return acc)) () tops
    found <- foldrM (collectTypeVarNames visited) [] types
    rigid <- filterM isRigid found
    return (Map.fromList [(_foundName f, ()) | f <- rigid])
  where
    isRigid f =
      do
        (Descriptor content _ _ _) <- UF.get (_foundVar f)
        return $
          case content of
            RigidVar _ -> True
            RigidSuper _ _ -> True
            _ -> False

-- | A name 'toNodeTypes' found, and whether it is kept as it stands.
data Found = Found
  { _foundFixed :: Bool,
    _foundName :: Name.Name,
    _foundVar :: Variable,
    _foundContent :: Name.Name -> Content
  }

-- | Note a variable's name for 'toNodeTypes', which decides after the walk.
--
-- 'addName' renames: two distinct rigid variables both called @a@ come out as
-- @a@ and @a1@, which is what a message showing one type at a time needs, and
-- what an annotation needs so that its own variables are distinct.
--
-- __Node types are not one type at a time.__ They are every node in the module
-- at once (`docs/m1a-node-types.md`), and two definitions each writing @a@ in
-- their own signature is ordinary rather than a clash: a rigid variable is
-- scoped to the definition whose annotation names it, and no node type mentions
-- two of them. Renaming there makes a body's type disagree with the signature
-- the body is checked against — which is invisible while nothing reads the two
-- together, and is exactly what a witness parameter is looked up by (§G26). So
-- a rigid variable keeps its name, and so does one a top-level annotation
-- published ('toNodeTypes' passes @True@ for those).
--
-- __A flexible variable is renamed on a clash.__ Its name is only a hint,
-- copied from the scheme it was instantiated from: @Nothing : Maybe a@ used
-- twice is two variables called @a@, and @{ a = Nothing, b = Nothing }@ in a
-- @let@ was recorded as @{ a : Maybe a, b : Maybe a }@ — one variable where
-- the checker has two, which a pass that believes the types lays out wrong
-- (`docs/m3-native.md` §NA3, D494).
foundName :: Bool -> Name.Name -> Variable -> (Name.Name -> Content) -> [Found] -> IO [Found]
foundName annotated name var makeContent found =
  do
    (Descriptor content _ _ _) <- UF.get var
    let rigid =
          case content of
            RigidVar _ -> True
            RigidSuper _ _ -> True
            _ -> False
    return (Found (annotated || rigid) name var makeContent : found)

type Register acc =
  Name.Name -> Variable -> (Name.Name -> Content) -> acc -> IO acc

-- | Every name already spoken for in what this walk can reach.
--
-- __The mark is a parameter because it says what "already visited" means.__
-- 'getVarNamesMark' is a constant, so a variable one walk has visited is
-- invisible to every later one — which is right for 'toAnnotation', where each
-- definition is asked about its own type once, and __wrong for
-- 'toNodeTypes'__, which runs after all of them and would collect almost
-- nothing. What it collects is the set a fresh name has to avoid, so collecting
-- nothing means inventing a name another variable in the module already has
-- (§G33.3).
varNames :: Mark -> Register acc -> Variable -> acc -> IO acc
varNames visited register var takenNames =
  do
    (Descriptor content rank mark copy) <- UF.get var
    if mark == visited
      then return takenNames
      else do
        UF.set var (Descriptor content rank visited copy)
        let recurse = varNames visited register
        case content of
          Error ->
            return takenNames
          FlexVar maybeName ->
            case maybeName of
              Nothing ->
                return takenNames
              Just name ->
                register name var (FlexVar . Just) takenNames
          FlexSuper super maybeName ->
            case maybeName of
              Nothing ->
                return takenNames
              Just name ->
                register name var (FlexSuper super . Just) takenNames
          RigidVar name ->
            register name var RigidVar takenNames
          RigidSuper super name ->
            register name var (RigidSuper super) takenNames
          Alias _ _ args _ ->
            foldrM recurse takenNames (map snd args)
          Structure flatType ->
            case flatType of
              App1 _ _ args ->
                foldrM recurse takenNames args
              Fun1 arg body ->
                recurse arg =<< recurse body takenNames
              EmptyRecord1 _ ->
                return takenNames
              Record1 fields extension ->
                recurse extension
                  =<< foldrM recurse takenNames (Map.elems fields)

-- REGISTER NAME / RENAME DUPLICATES

addName :: Int -> Name.Name -> Variable -> (Name.Name -> Content) -> Map.Map Name.Name Variable -> IO (Map.Map Name.Name Variable)
addName index givenName var makeContent takenNames =
  let indexedName =
        Name.fromTypeVariable givenName index
   in case Map.lookup indexedName takenNames of
        Nothing ->
          do
            if indexedName == givenName
              then return ()
              else UF.modify var $ \(Descriptor _ rank mark copy) ->
                Descriptor (makeContent indexedName) rank mark copy
            return $ Map.insert indexedName var takenNames
        Just otherVar ->
          do
            same <- UF.equivalent var otherVar
            if same
              then return takenNames
              else addName (index + 1) givenName var makeContent takenNames

-- ROW ENDS

-- | Where a record's row ends, followed through the records a row is kept
-- as after meeting an open one: 'Nothing' for an open row or anything that
-- is not a record.
rowEnd :: Variable -> IO (Maybe Closure)
rowEnd var =
  do
    Descriptor content _ _ _ <- UF.get var
    case content of
      Structure (EmptyRecord1 closure) -> return (Just closure)
      Structure (Record1 _ ext) -> rowEnd ext
      Alias _ _ _ real -> rowEnd real
      _ -> return Nothing

isRefined :: Maybe Closure -> Bool
isRefined end =
  case end of
    Just (Refined _ _) -> True
    _ -> False
