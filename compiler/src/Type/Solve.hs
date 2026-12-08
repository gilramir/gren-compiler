{-# LANGUAGE OverloadedStrings #-}
{-# OPTIONS_GHC -Wall #-}

module Type.Solve
  ( run,
    Solved (..),
  )
where

import AST.Canonical qualified as Can
import Control.Monad
import Core.AST qualified as Core
import Data.Map.Strict ((!))
import Data.IORef (IORef, modifyIORef', newIORef, readIORef)
import Data.IntMap.Strict qualified as IntMap
import Data.Map.Strict qualified as Map
import Data.Maybe qualified as Maybe
import Data.Name qualified as Name
import Data.NonEmptyList qualified as NE
import Data.Vector qualified as Vector
import Data.Vector.Mutable qualified as MVector
import Gren.ModuleName qualified as ModuleName
import Reporting.Annotation qualified as A
import Reporting.Error.Type qualified as Error
import Type.Class qualified as Class
import Type.Occurs qualified as Occurs
import Type.Type as Type
import Type.Unify qualified as Unify
import Type.UnionFind qualified as UF

-- RUN SOLVER

run :: Constraint -> IO (Either (NE.List Error.Error) Solved)
run constraint =
  do
    pools <- MVector.replicate 8 []
    closed <- newIORef Map.empty

    (State env mark errors regionedNodes literals _) <-
      solve Map.empty outermostRank pools (emptyState closed) constraint
    let nodes = Map.map snd regionedNodes

    -- A cycle the lets' occurs checks did not see, before anything below
    -- walks the node types, which would never end (see 'Occurs.cyclic').
    infinite <-
      case errors of
        [] -> firstCyclic (Map.elems regionedNodes)
        _ -> return Nothing

    case maybe errors (: errors) infinite of
      [] ->
        do
          -- The second of defaulting's two moments; see 'defaultAmbiguous'.
          defaultStuck (nextMark mark) (Map.elems env) (Map.elems nodes)
          -- The rigid names the module's signatures use, which an invented
          -- name in an annotation must not take (review-2026-11-21 T2); a
          -- mark past every other walk's.
          rigids <- Type.rigidNames (nextMark (nextMark (nextMark mark))) (Map.elems env) (Map.elems nodes)
          annotations <- traverse (Type.toAnnotationAvoiding rigids) env
          -- A mark of its own, past the one 'defaultStuck' just used, because
          -- the constant one every annotation walk shares would say every
          -- variable had already been visited.
          (nodeTypes, coreNodeTypes, constrained) <- Type.toNodeTypes (nextMark (nextMark mark)) (Map.elems env) nodes
          let defaults = Map.mapMaybe (fmap atom . Class.defaultsTo) constrained
          -- After defaulting, because that is what closes a bare literal's
          -- variable at `Int` and the range to check against is the closed
          -- one's (`docs/m1b-int.md` §I20).
          widths <- traverse resolveWidth (reverse literals)
          return (Right (Solved annotations nodeTypes coreNodeTypes defaults widths))
      e : es ->
        return $ Left (NE.List e es)

-- | The first node whose type holds a cycle, as an INFINITE TYPE at its
-- region ('Occurs.cyclic'). Every node shares one table, so each class is
-- walked once.
firstCyclic :: [(A.Region, Type)] -> IO (Maybe Error.Error)
firstCyclic regioned =
  do
    table <- newIORef mempty
    let check [] = return Nothing
        check ((region, tipe) : rest) =
          do
            found <- firstCyclicVar table (typeVariables tipe)
            case found of
              Just var ->
                do
                  errorType <- Type.toErrorType var
                  return (Just (Error.InfiniteType region (Name.fromChars "this expression") errorType))
              Nothing ->
                check rest
    check regioned

firstCyclicVar :: IORef (IntMap.IntMap Int) -> [Variable] -> IO (Maybe Variable)
firstCyclicVar _ [] = return Nothing
firstCyclicVar table (var : vars) =
  do
    found <- Occurs.cyclic table var
    if found then return (Just var) else firstCyclicVar table vars

-- | The variables a constraint-level type mentions, its only way to a cycle.
typeVariables :: Type -> [Variable]
typeVariables tipe =
  case tipe of
    PlaceHolder _ -> []
    VarN var -> [var]
    AliasN _ _ args real -> concatMap (typeVariables . snd) args ++ typeVariables real
    AppN _ _ args -> concatMap typeVariables args
    FunN a b -> typeVariables a ++ typeVariables b
    EmptyRecordN _ -> []
    RecordN fields ext -> concatMap typeVariables (Map.elems fields) ++ typeVariables ext

-- | What a successful solve produces.
--
-- The annotations are the generalized types of the module's top-level
-- definitions, which is all anything before Core wanted. The node types are
-- one entry per expression node, which is what a typed Core needs and what
-- nothing used to compute (`docs/m1a-node-types.md`).
data Solved = Solved
  { _annotations :: Map.Map Name.Name Can.Annotation,
    _nodeTypes :: Map.Map Can.NodeId Can.Type,
    -- | The same types lowered to Core, each built once with its variable
    -- (`m3-sweep.md` §SW44, D743), which the lowering reads.
    _coreNodeTypes :: Map.Map Can.NodeId Core.Type,
    -- | What `classes.md` §0 makes of each constrained type variable in those
    -- types: @Int@, @Float@, or no entry where no candidate admits it.
    --
    -- 'defaultAmbiguous' and 'defaultStuck' apply the rule where the solver can
    -- see that nothing will ever reach a variable. An /open/ constraint is not
    -- something the solver can see at all (D130), so the third place the rule
    -- is needed is one the elaborator finds (§G33.2) — and this is the answer
    -- it needs, computed here because @Type.Class@ is the table it is read off.
    _defaults :: Map.Map Name.Name Can.Type,
    -- | Every numeric literal in the module, with the @Basics@ type it came
    -- out at and the region it was written in — D63's range check, which
    -- `Compile` runs because it is the phase that can report an error
    -- (`docs/m1b-int.md` §I20).
    --
    -- 'Nothing' for the type is a literal whose type is still a variable,
    -- which 'Core.Lower.Literal' lowers at the @Int@ case.
    _literalWidths :: [(LiteralSite, A.Region, Integer, Maybe Name.Name)]
  }

resolveWidth :: (LiteralSite, A.Region, Integer, Type) -> IO (LiteralSite, A.Region, Integer, Maybe Name.Name)
resolveWidth (site, region, value, tipe) =
  do
    name <- Type.numericName tipe
    return (site, region, value, name)

emptyState :: Closed -> State
emptyState closed =
  State Map.empty (nextMark noMark) [] Map.empty [] closed

-- SOLVER

type Env =
  Map.Map Name.Name Variable

type Pools =
  MVector.IOVector [Variable]

data State = State
  { _env :: Env,
    _mark :: Mark,
    _errors :: [Error.Error],
    -- | The constraint-level type recorded for each expression node, zonked
    -- once at the end of the solve rather than as it is recorded — a node's
    -- type is not final until everything that can unify with it has run.
    _nodes :: Map.Map Can.NodeId (A.Region, Type),
    -- | 'CLiteral's, newest first; reversed once at the end so that a module's
    -- errors come out in source order.
    _literals :: [(LiteralSite, A.Region, Integer, Type)],
    -- | The module's closed aliases, one variable each (§CR7).
    _closed :: Closed
  }

atom :: (ModuleName.Canonical, Name.Name) -> Can.Type
atom (home, name) =
  Can.TType home name []

solve :: Env -> Int -> Pools -> State -> Constraint -> IO State
solve env rank pools state constraint =
  case constraint of
    CTrue ->
      return state
    CSaveTheEnvironment ->
      return (state {_env = env})
    CEqual region category tipe expectation ->
      do
        actual <- typeToVariable (_closed state) rank pools tipe
        expected <- expectedToVariable (_closed state) rank pools expectation
        answer <- Unify.unify actual expected
        case answer of
          Unify.Ok vars ->
            do
              introduceUnified rank pools vars
              return state
          Unify.Err vars actualType expectedType ->
            do
              introduceUnified rank pools vars
              return $
                addError state $
                  Error.BadExpr region category actualType $
                    Error.typeReplace expectation expectedType
    CLocal region name expectation ->
      do
        actual <- makeCopy rank pools (env ! name)
        expected <- expectedToVariable (_closed state) rank pools expectation
        answer <- Unify.unify actual expected
        case answer of
          Unify.Ok vars ->
            do
              introduceUnified rank pools vars
              return state
          Unify.Err vars actualType expectedType ->
            do
              introduceUnified rank pools vars
              return $
                addError state $
                  Error.BadExpr region (Error.Local name) actualType $
                    Error.typeReplace expectation expectedType
    CForeign region name (Can.Forall freeVars srcType) expectation ->
      do
        actual <- srcTypeToVariable rank pools freeVars srcType
        expected <- expectedToVariable (_closed state) rank pools expectation
        answer <- Unify.unify actual expected
        case answer of
          Unify.Ok vars ->
            do
              introduceUnified rank pools vars
              return state
          Unify.Err vars actualType expectedType ->
            do
              introduceUnified rank pools vars
              return $
                addError state $
                  Error.BadExpr region (Error.Foreign name) actualType $
                    Error.typeReplace expectation expectedType
    CPattern region category tipe expectation ->
      do
        actual <- typeToVariable (_closed state) rank pools tipe
        expected <- patternExpectationToVariable (_closed state) rank pools expectation
        answer <- Unify.unify actual expected
        case answer of
          Unify.Ok vars ->
            do
              introduceUnified rank pools vars
              return state
          Unify.Err vars actualType expectedType ->
            do
              introduceUnified rank pools vars
              return $
                addError state $
                  Error.BadPattern
                    region
                    category
                    actualType
                    (Error.ptypeReplace expectation expectedType)
    CLiteral site region value tipe ->
      -- Recorded and not checked: the type is a variable until the solve ends.
      return state {_literals = (site, region, value, tipe) : _literals state}
    CNode nid region tipe ->
      -- Recording only. Nothing is unified and no variable is allocated, so a
      -- CNode cannot change what typechecks or what generalizes.
      return state {_nodes = Map.insert nid (region, tipe) (_nodes state)}
    CAnd constraints ->
      foldM (solve env rank pools) state constraints
    CLet [] flexs _ headerCon CTrue ->
      do
        introduce rank pools flexs
        solve env rank pools state headerCon
    CLet [] [] header headerCon subCon ->
      do
        state1 <- solve env rank pools state headerCon
        locals <- traverse (A.traverse (typeToVariable (_closed state) rank pools)) header
        let newEnv = Map.union env (Map.map A.toValue locals)
        state2 <- solve newEnv rank pools state1 subCon
        foldM occurs state2 $ Map.toList locals
    CRestrict (CLet rigids flexs header headerCon subCon) ->
      solveLet True env rank pools state rigids flexs header headerCon subCon
    CRestrict other ->
      solve env rank pools state other
    CLet rigids flexs header headerCon subCon ->
      solveLet False env rank pools state rigids flexs header headerCon subCon

-- | The general 'CLet': solve the header one rank deeper, pop that rank, then
-- the body. @restricted@ is 'CRestrict' (D157).
solveLet :: Bool -> Env -> Int -> Pools -> State -> [Variable] -> [Variable] -> Map.Map Name.Name (A.Located Type) -> Constraint -> Constraint -> IO State
solveLet restricted env rank pools state rigids flexs header headerCon subCon =
      do
        -- work in the next pool to localize header
        let nextRank = rank + 1
        let poolsLength = MVector.length pools
        nextPools <-
          if nextRank < poolsLength
            then return pools
            else MVector.grow pools poolsLength

        -- introduce variables
        let vars = rigids ++ flexs
        forM_ vars $ \var ->
          UF.modify var $ \(Descriptor content _ mark copy) ->
            Descriptor content nextRank mark copy
        MVector.write nextPools nextRank vars

        -- run solver in next pool
        locals <- traverse (A.traverse (typeToVariable (_closed state) nextRank nextPools)) header
        (State savedEnv mark errors nodes literals closed) <-
          solve env nextRank nextPools state headerCon

        let youngMark = mark
        let visitMark = nextMark youngMark
        let headerMark = nextMark visitMark
        let finalMark = nextMark headerMark

        -- pop pool
        generalized <- generalize restricted youngMark visitMark nextRank nextPools
        MVector.write nextPools nextRank []

        -- close the ambiguous constrained variables (`classes.md` §0)
        defaultAmbiguous headerMark (map A.toValue (Map.elems locals)) generalized

        -- An annotation's variables must have generalized. One that did not
        -- was tied to a variable of an enclosing rank: the definition uses
        -- something the enclosing definition fixed. That is the program's
        -- mistake, and it was an `error` here that ended the compiler's
        -- thread (compiler#105, #187; geng-lang gren-open-issues.md §GI3).
        tooGeneral <- notGeneric rigids
        reported <- traverse (tooGeneralError header) tooGeneral
        let errors1 = reverse (Maybe.catMaybes reported) ++ errors

        let newEnv = Map.union env (Map.map A.toValue locals)
        let tempState = State savedEnv finalMark errors1 nodes literals closed
        newState <- solve newEnv rank nextPools tempState subCon

        foldM occurs newState (Map.toList locals)

-- | The annotation's variables that did not generalize (rank /= noRank), each
-- once, with its name, and made 'Error' so that nothing after reports them
-- again.
notGeneric :: [Variable] -> IO [Name.Name]
notGeneric rigids =
  fmap Maybe.catMaybes $
    forM rigids $ \var ->
      do
        (Descriptor content rank _ _) <- UF.get var
        if rank == noRank
          then return Nothing
          else do
            UF.set var (Descriptor Error noRank noMark Nothing)
            return $
              case content of
                RigidVar name -> Just name
                RigidSuper _ name -> Just name
                _ -> Just (Name.fromChars "a")

-- | The report for one such variable, at the let's annotated definition: the
-- header's one name, as a typed definition's let has.
tooGeneralError :: Map.Map Name.Name (A.Located Type) -> Name.Name -> IO (Maybe Error.Error)
tooGeneralError header variable =
  return $
    case Map.toList header of
      (name, A.At region _) : _ ->
        Just (Error.AnnotationTooGeneral region name variable)
      [] ->
        error
          "You ran into a compiler bug: an annotation's type variable did not\
          \ generalize in a let with no definition. Please report it at\
          \ <https://github.com/geng-language/geng/issues>."

-- EXPECTATIONS TO VARIABLE

expectedToVariable :: Closed -> Int -> Pools -> Error.Expected Type -> IO Variable
expectedToVariable closed rank pools expectation =
  typeToVariable closed rank pools $
    case expectation of
      Error.NoExpectation tipe ->
        tipe
      Error.FromContext _ _ tipe ->
        tipe
      Error.FromAnnotation _ _ _ tipe ->
        tipe

patternExpectationToVariable :: Closed -> Int -> Pools -> Error.PExpected Type -> IO Variable
patternExpectationToVariable closed rank pools expectation =
  typeToVariable closed rank pools $
    case expectation of
      Error.PNoExpectation tipe ->
        tipe
      Error.PFromContext _ _ tipe ->
        tipe

-- ERROR HELPERS

addError :: State -> Error.Error -> State
addError (State savedEnv rank errors nodes literals closed) err =
  State savedEnv rank (err : errors) nodes literals closed

-- OCCURS CHECK

occurs :: State -> (Name.Name, A.Located Variable) -> IO State
occurs state (name, A.At region variable) =
  do
    hasOccurred <- Occurs.occurs variable
    if hasOccurred
      then do
        errorType <- Type.toErrorType variable
        (Descriptor _ rank mark copy) <- UF.get variable
        UF.set variable (Descriptor Error rank mark copy)
        return $ addError state (Error.InfiniteType region name errorType)
      else return state

-- GENERALIZE

-- | Every variable has rank less than or equal to the maxRank of the pool.
-- This sorts variables into the young and old pools accordingly.
--
-- __Returns the variables it generalized__, which is what 'defaultAmbiguous'
-- needs and the only reason this is not @IO ()@. They are the candidates and
-- not the answer: a generalized variable is ambiguous only if the header does
-- not mention it, which is a question this function has no way to ask.
generalize :: Bool -> Mark -> Mark -> Int -> Pools -> IO [Variable]
generalize restricted youngMark visitMark youngRank pools =
  do
    youngVars <- MVector.read pools youngRank
    rankTable <- poolToRankTable youngMark youngRank youngVars

    -- get the ranks right for each entry.
    -- start at low ranks so that we only have to pass
    -- over the information once.
    Vector.imapM_
      (\rank table -> mapM_ (adjustRank youngMark visitMark rank) table)
      rankTable

    -- For variables that have rank lowerer than youngRank, register them in
    -- the appropriate old pool if they are not redundant.
    Vector.forM_ (Vector.unsafeInit rankTable) $ \vars ->
      forM_ vars $ \var ->
        do
          isRedundant <- UF.redundant var
          if isRedundant
            then return ()
            else do
              (Descriptor _ rank _ _) <- UF.get var
              MVector.modify pools (var :) rank

    -- For variables with rank youngRank
    --   If rank < youngRank: register in oldPool
    --   otherwise generalize
    fmap Maybe.catMaybes $
      forM (Vector.unsafeLast rankTable) $ \var ->
        do
          isRedundant <- UF.redundant var
          if isRedundant
            then return Nothing
            else do
              (Descriptor content rank mark copy) <- UF.get var
              if rank < youngRank
                then do
                  MVector.modify pools (var :) rank
                  return Nothing
                else
                  if restricted && isConstrained content
                    then do
                      -- D157 (`classes.md` §0.3): what monomorphic is in this
                      -- solver's vocabulary. The variable goes where a variable
                      -- that was never young would, one rank out and in that
                      -- rank's pool, so it stays unifiable by whatever comes
                      -- next and a use site can pin it.
                      UF.set var $ Descriptor content (youngRank - 1) mark copy
                      MVector.modify pools (var :) (youngRank - 1)
                      return Nothing
                    else do
                      UF.set var $ Descriptor content noRank mark copy
                      return (Just var)

-- | A variable a class constraint qualifies. Only the closed classes reach the
-- unifier (D130); an open one is 'Type.Resolve'\'s half of the same rule (D137).
isConstrained :: Content -> Bool
isConstrained content =
  case content of
    FlexSuper _ _ -> True
    _ -> False

-- DEFAULTING

-- | `classes.md` §0: an ambiguous constrained variable takes the default.
--
-- __What ambiguous means here.__ A variable this generalization made generic
-- and the header does not mention is one nothing will ever instantiate: it is
-- not part of any definition's type, so no use site can pin it down and no
-- later constraint can reach it. If it carries classes, it is stuck at
-- @number@ forever, which is the state §G23.5 measured — `same 3 3` reports
-- `UNCONSTRAINED TYPE VARIABLE` naming `number`, because a variable is not
-- something an instance can be picked by.
--
-- __Why the header is the whole test.__ Reachability from the header is what
-- separates the ambiguous case from the legitimately polymorphic one, and the
-- difference is not academic: an unannotated @zero = 0@ generalizes to
-- @number@, its variable /is/ the header's, and defaulting it would make
-- @zero@ an @Int@ and @zero + 1.5@ an error. §0 says an exported polymorphic
-- numeric constant is not an ambiguity case; this is that sentence, and it is
-- also why a __rigid__ variable is not a candidate. A rigid one is the
-- annotation's, so `zero : Num a => a` keeps its @a@ by construction rather
-- than by a rule about annotations.
--
-- __Marks, not a set.__ The reachable variables are marked, exactly as
-- 'adjustRank' marks the ones it has visited, because 'Variable' is a
-- union-find point with no ordering to put in a set and because the mark
-- doubles as the cycle guard a recursive type needs.
defaultAmbiguous :: Mark -> [Variable] -> [Variable] -> IO ()
defaultAmbiguous headerMark headerVars generalized =
  do
    mapM_ (markReachable headerMark) headerVars
    forM_ generalized $ \var ->
      do
        (Descriptor content _ mark copy) <- UF.get var
        case content of
          FlexSuper classes _
            | mark /= headerMark,
              Just (home, name) <- Class.defaultsTo classes ->
                -- `outermostRank`, not the `noRank` it was just given: the
                -- variable is a closed type now, so 'makeCopyHelp' should share
                -- it rather than copy one per use, which is the rank a concrete
                -- nullary type has anyway ('adjustRankContent' on an `App1` with
                -- no arguments).
                UF.set var $ Descriptor (Structure (App1 home name [])) outermostRank mark copy
          _ ->
            return ()

-- | The other moment: a constrained variable the whole solve left stuck.
--
-- __Why one moment is not enough.__ 'defaultAmbiguous' fires where a rank is
-- popped, and the most ordinary program in the language never pops one. An
-- annotated definition whose type has no variables — @main : String@ — is a
-- @CLet [] [] header ...@, which solves its body at the /current/ rank and
-- generalizes nothing. So the @number@ in @same 3 3@ inside such a definition
-- is never young, never generalized, and never seen by the other moment. This
-- was measured before it was written down: with only the generalization-time
-- rule in place, `same 3 3` still reported `UNCONSTRAINED TYPE VARIABLE`, and
-- not one 'FlexSuper' reached 'generalize' in the whole module.
--
-- __One rule, two witnesses that nothing can reach a variable.__ At a
-- generalization it is that the header does not mention it. Here it is that the
-- module's environment does not mention it and generalization never made it
-- generic — the solve is over, so a variable no published type contains is one
-- nothing can unify with and nothing can instantiate.
--
-- __The @noRank@ half of that test is what protects a local polymorphic
-- binding.__ @let double x = x + x in …@ generalizes to @number -> number@ and
-- each use instantiates a copy; the generic variable is in no top-level type,
-- so the environment test alone would default it and leave a binder typed @Int@
-- under uses typed @Float@. It was already generalized, so it is somebody's,
-- and it is left alone. (This example was @let n = 1@ until D157, which keeps
-- that binding's variable monomorphic, so that the use pins it and this moment
-- closes it only when nothing does. `m1b-ryu.md` §Y13 is what the generic
-- version cost.)
--
-- The sweep is over the recorded node types because that — with the annotations,
-- which come out of the same environment — is everything anything downstream
-- reads. A variable in neither is one no one asks about.
--
-- __The environment is swept too, since D157__ (@classes.md@ §0.3). It used to
-- be marked reachable first and skipped, on the grounds that a variable a
-- top-level type contains is that definition's. A generalized one still is, and
-- the @noRank@ test says so on its own. What D157 adds is a top-level value's
-- constrained variable that was kept monomorphic and that no use pinned —
-- @loose = 1@ — and that one is exactly what this moment closes. Left for
-- 'Type.Resolve' instead, it was closed by a substitution keyed by the
-- variable's /name/, and @loose = 1@ beside @looseFraction = 0.5@ came out a
-- @Float@, because both variables are called @number@.
defaultStuck :: Mark -> [Variable] -> [Type] -> IO ()
defaultStuck mark envVars nodeTypes =
  do
    mapM_ (sweepVar mark) envVars
    mapM_ (sweepType mark) nodeTypes

-- | Walk a recorded node type down to its variables.
sweepType :: Mark -> Type -> IO ()
sweepType mark tipe =
  case tipe of
    PlaceHolder _ -> return ()
    AliasN _ _ args realType ->
      mapM_ (sweepType mark . snd) args >> sweepType mark realType
    VarN var -> sweepVar mark var
    AppN _ _ args -> mapM_ (sweepType mark) args
    FunN arg result -> sweepType mark arg >> sweepType mark result
    EmptyRecordN _ -> return ()
    RecordN fields ext ->
      mapM_ (sweepType mark) (Map.elems fields) >> sweepType mark ext

-- | Default one variable if it is stuck, and walk what is under it.
--
-- The mark does double duty, as it does in 'adjustRank': a variable the
-- environment reached carries it already and is skipped, and a variable this
-- sweep has handled carries it afterwards. Both mean "not a candidate", so one
-- mark says both and the walk terminates on a recursive type.
sweepVar :: Mark -> Variable -> IO ()
sweepVar mark var =
  do
    (Descriptor content rank varMark copy) <- UF.get var
    if varMark == mark
      then return ()
      else do
        UF.set var (Descriptor content rank mark copy)
        case content of
          FlexSuper classes _
            | rank /= noRank,
              Just (home, name) <- Class.defaultsTo classes ->
                UF.set var $ Descriptor (Structure (App1 home name [])) outermostRank mark copy
          Structure flatType ->
            () <$ traverseFlatType (\v -> sweepVar mark v >> return v) flatType
          Alias _ _ args realType ->
            do
              mapM_ (sweepVar mark . snd) args
              sweepVar mark realType
          _ ->
            return ()

-- | Mark a variable and everything under it, for 'defaultAmbiguous'.
markReachable :: Mark -> Variable -> IO ()
markReachable headerMark var =
  do
    (Descriptor content rank mark copy) <- UF.get var
    if mark == headerMark
      then return ()
      else do
        UF.set var (Descriptor content rank headerMark copy)
        case content of
          Structure flatType ->
            () <$ traverseFlatType (\v -> markReachable headerMark v >> return v) flatType
          Alias _ _ args realType ->
            do
              mapM_ (markReachable headerMark . snd) args
              markReachable headerMark realType
          _ ->
            return ()

poolToRankTable :: Mark -> Int -> [Variable] -> IO (Vector.Vector [Variable])
poolToRankTable youngMark youngRank youngInhabitants =
  do
    mutableTable <- MVector.replicate (youngRank + 1) []

    -- Sort the youngPool variables into buckets by rank.
    forM_ youngInhabitants $ \var ->
      do
        (Descriptor content rank _ copy) <- UF.get var
        UF.set var (Descriptor content rank youngMark copy)
        MVector.modify mutableTable (var :) rank

    Vector.unsafeFreeze mutableTable

-- ADJUST RANK

--
-- Adjust variable ranks such that ranks never increase as you move deeper.
-- This way the outermost rank is representative of the entire structure.
--
adjustRank :: Mark -> Mark -> Int -> Variable -> IO Int
adjustRank youngMark visitMark groupRank var =
  do
    (Descriptor content rank mark copy) <- UF.get var
    if mark == youngMark
      then do
        -- Set the variable as marked first because it may be cyclic.
        UF.set var $ Descriptor content rank visitMark copy
        maxRank <- adjustRankContent youngMark visitMark groupRank content
        UF.set var $ Descriptor content maxRank visitMark copy
        return maxRank
      else
        if mark == visitMark
          then return rank
          else do
            let minRank = min groupRank rank
            -- TODO how can minRank ever be groupRank?
            UF.set var $ Descriptor content minRank visitMark copy
            return minRank

adjustRankContent :: Mark -> Mark -> Int -> Content -> IO Int
adjustRankContent youngMark visitMark groupRank content =
  let go = adjustRank youngMark visitMark groupRank
   in case content of
        FlexVar _ ->
          return groupRank
        FlexSuper _ _ ->
          return groupRank
        RigidVar _ ->
          return groupRank
        RigidSuper _ _ ->
          return groupRank
        Structure flatType ->
          case flatType of
            App1 _ _ args ->
              foldM (\rank arg -> max rank <$> go arg) outermostRank args
            Fun1 arg result ->
              max <$> go arg <*> go result
            EmptyRecord1 _ ->
              -- THEORY: an empty record never needs to get generalized. A
              -- literal's ('Born', geng-lang @m4-refine-t1.md@ Dnene68) is
              -- shared by every use of a generalized definition, so a
              -- literal that becomes an alias's anywhere is the alias's
              -- where it is written, and asked there.
              return outermostRank
            Record1 fields extension ->
              do
                extRank <- go extension
                foldM (\rank field -> max rank <$> go field) extRank fields
        Alias _ _ args _ ->
          -- THEORY: anything in the realVar would be outermostRank
          foldM (\rank (_, argVar) -> max rank <$> go argVar) outermostRank args
        Error ->
          return groupRank

-- REGISTER VARIABLES

-- | The variables a unification made, into this rank's pool. Each was made at
-- the lower of the two sides' ranks, and may since have been merged into a
-- class of a lower rank still, so it keeps a lower rank than this one. Setting
-- it to this rank, as 'introduce' does a new variable, raised that class's
-- rank above the pool that held it. When that pool's 'generalize' sorted its
-- variables by rank, the class's rank was past the end of the table:
-- "index out of bounds (3,3)" and a compiler that stopped with "thread blocked
-- indefinitely in an MVar operation", on programs with a type error in a
-- record update or a field access in a `let` (compiler#105; geng-lang
-- gren-open-issues.md §GI3, §GI9). A variable with no rank yet takes this one.
introduceUnified :: Int -> Pools -> [Variable] -> IO ()
introduceUnified rank pools variables =
  do
    MVector.modify pools (variables ++) rank
    forM_ variables $ \var ->
      UF.modify var $ \(Descriptor content old mark copy) ->
        Descriptor content (if old == noRank then rank else min old rank) mark copy

introduce :: Int -> Pools -> [Variable] -> IO ()
introduce rank pools variables =
  do
    MVector.modify pools (variables ++) rank
    forM_ variables $ \var ->
      UF.modify var $ \(Descriptor content _ mark copy) ->
        Descriptor content rank mark copy

-- TYPE TO VARIABLE

typeToVariable :: Closed -> Int -> Pools -> Type -> IO Variable
typeToVariable closed rank pools tipe =
  typeToVar closed rank pools Map.empty tipe

-- PERF working with @mgriffith we noticed that a 784 line entry in a `let` was
-- causing a ~1.5 second slowdown. Moving it to the top-level to be a function
-- saved all that time. The slowdown seems to manifest in `typeToVar` and in
-- `register` in particular. Have not explored further yet. Top-level definitions
-- are recommended in cases like this anyway, so there is at least a safety
-- valve for now.
--
typeToVar :: Closed -> Int -> Pools -> Map.Map Name.Name Variable -> Type -> IO Variable
typeToVar closed rank pools aliasDict tipe =
  let go = typeToVar closed rank pools aliasDict
   in case tipe of
        VarN v ->
          return v
        AppN home name args ->
          do
            argVars <- traverse go args
            register rank pools (Structure (App1 home name argVars))
        FunN a b ->
          do
            aVar <- go a
            bVar <- go b
            register rank pools (Structure (Fun1 aVar bVar))
        AliasN home name args aliasType
          | Just argKeys <- traverse (closedKey . snd) args ->
              sharedAlias closed (ClosedKey home name argKeys) tipe $
                do
                  argVars <- traverse (traverse go) args
                  aliasVar <- typeToVar closed rank pools (Map.fromList argVars) aliasType
                  register rank pools (Alias home name argVars aliasVar)
          | otherwise ->
              do
                argVars <- traverse (traverse go) args
                aliasVar <- typeToVar closed rank pools (Map.fromList argVars) aliasType
                register rank pools (Alias home name argVars aliasVar)
        PlaceHolder name ->
          return (aliasDict ! name)
        RecordN fields ext ->
          do
            fieldVars <- traverse go fields
            extVar <- go ext
            register rank pools (Structure (Record1 fieldVars extVar))
        EmptyRecordN closure ->
          register rank pools (emptyRecord1 closure)

-- CLOSED ALIASES

-- | One variable for each closed alias a module's constraints mention (geng-lang
-- @m4-compiler-ram.md@ §CR7, Dgmk41). An annotation's alias is a constraint
-- type holding its whole expansion, and 'typeToVar' built all of it at each
-- mention: puritty's @Model@, 70 fields of other aliases, 137 signatures, was
-- 93% of a 3.45 GB heap. A closed type has no variable for unification to
-- bind, so every mention's copy was equal; one, at the outermost rank as a
-- closed nullary type already is, serves them all. Its points are
-- 'UF.freshShared', so "Type.Unify" keeps a mismatch from making it @Error@
-- for every mention at once.
type Closed =
  IORef (Map.Map ClosedKey (Maybe Variable))

-- | An alias and its arguments, each closed. An alias's expansion is fixed by
-- its arguments, so they are the whole key.
data ClosedKey
  = ClosedKey ModuleName.Canonical Name.Name [ArgKey]
  deriving (Eq, Ord)

data ArgKey
  = KAlias ModuleName.Canonical Name.Name [ArgKey]
  | KApp ModuleName.Canonical Name.Name [ArgKey]
  | KFun ArgKey ArgKey
  | KRecord [(Name.Name, ArgKey)]
  deriving (Eq, Ord)

-- | An argument's key, 'Nothing' if it holds a variable or an open record.
closedKey :: Type -> Maybe ArgKey
closedKey tipe =
  case tipe of
    AliasN home name args _ -> KAlias home name <$> traverse (closedKey . snd) args
    AppN home name args -> KApp home name <$> traverse closedKey args
    FunN a b -> KFun <$> closedKey a <*> closedKey b
    -- only a record written out is shared: a literal's and a nominal
    -- alias's row ends are their own (Dnene68)
    RecordN fields (EmptyRecordN Written) -> KRecord <$> traverse (traverse closedKey) (Map.toList fields)
    EmptyRecordN Written -> Just (KRecord [])
    EmptyRecordN _ -> Nothing
    RecordN _ _ -> Nothing
    VarN _ -> Nothing
    PlaceHolder _ -> Nothing

-- | The alias's one variable, built the first time it is asked for. Its
-- expansion is checked closed then, once; one that is not (which a closed
-- argument list should rule out) is built at each mention as before, by
-- @perMention@.
sharedAlias :: Closed -> ClosedKey -> Type -> IO Variable -> IO Variable
sharedAlias closed key tipe perMention =
  do
    known <- readIORef closed
    case Map.lookup key known of
      Just (Just var) ->
        return var
      Just Nothing ->
        perMention
      Nothing ->
        if closedType tipe
          then do
            var <- closedAlias closed tipe
            modifyIORef' closed (Map.insert key (Just var))
            return var
          else do
            modifyIORef' closed (Map.insert key Nothing)
            perMention

-- | An alias's own variable, its arguments and expansion through
-- 'closedToVar', so a closed alias inside it is shared as well.
closedAlias :: Closed -> Type -> IO Variable
closedAlias closed tipe =
  case tipe of
    AliasN home name args aliasType ->
      do
        argVars <- traverse (traverse (closedToVar closed Map.empty)) args
        aliasVar <- closedToVar closed (Map.fromList argVars) aliasType
        UF.freshShared (Descriptor (Alias home name argVars aliasVar) outermostRank noMark Nothing)
    _ ->
      closedToVar closed Map.empty tipe

-- | Whether a type holds no variable: its alias placeholders are its own
-- arguments'.
closedType :: Type -> Bool
closedType tipe =
  case tipe of
    AliasN _ _ args aliasType -> all (closedType . snd) args && closedType aliasType
    AppN _ _ args -> all closedType args
    FunN a b -> closedType a && closedType b
    RecordN fields ext -> all closedType fields && closedType ext
    EmptyRecordN _ -> True
    PlaceHolder _ -> True
    VarN _ -> False

-- | A closed type's variables, shared, at the outermost rank, and in no pool:
-- nothing at that rank is ever generalized. A nested closed alias is the
-- module's one variable for it too.
closedToVar :: Closed -> Map.Map Name.Name Variable -> Type -> IO Variable
closedToVar closed aliasDict tipe =
  let go = closedToVar closed aliasDict
      shared content = UF.freshShared (Descriptor content outermostRank noMark Nothing)
      build home name args aliasType =
        do
          argVars <- traverse (traverse go) args
          aliasVar <- closedToVar closed (Map.fromList argVars) aliasType
          shared (Alias home name argVars aliasVar)
   in case tipe of
        AliasN home name args aliasType
          | Just argKeys <- traverse (closedKey . snd) args ->
              sharedAlias closed (ClosedKey home name argKeys) tipe (build home name args aliasType)
          | otherwise ->
              build home name args aliasType
        AppN home name args ->
          do
            argVars <- traverse go args
            shared (Structure (App1 home name argVars))
        FunN a b ->
          do
            aVar <- go a
            bVar <- go b
            shared (Structure (Fun1 aVar bVar))
        RecordN fields ext ->
          do
            fieldVars <- traverse go fields
            extVar <- go ext
            shared (Structure (Record1 fieldVars extVar))
        EmptyRecordN closure ->
          shared (emptyRecord1 closure)
        PlaceHolder name ->
          return (aliasDict ! name)
        VarN var ->
          -- 'closedType' rules this out
          return var

register :: Int -> Pools -> Content -> IO Variable
register rank pools content =
  do
    var <- UF.fresh (Descriptor content rank noMark Nothing)
    MVector.modify pools (var :) rank
    return var

emptyRecord1 :: Closure -> Content
emptyRecord1 closure =
  Structure (EmptyRecord1 closure)

-- SOURCE TYPE TO VARIABLE

-- | An annotation's bound variables become unification variables, under the
-- constraints the annotation was written with.
--
-- __This is where §G21.3's unenforced promise is spent__ (D135). It read the
-- variable's *name* through verbs 3 to 6, because `Class.Class` was an enum of
-- names no module declared; `Basics` declares the closed ones now, so
-- `Class.fromContext` reads the resolved constraint list and `Num a =>` is
-- enforced here, by unification, at the definition and at every use of it.
--
-- An /open/ class in the list leaves the variable flexible on purpose. It is
-- `Type.Resolve`'s to discharge and D130 is the rule: the two mechanisms divide
-- here and nowhere else.
srcTypeToVariable :: Int -> Pools -> Can.FreeVars -> Can.Type -> IO Variable
srcTypeToVariable rank pools freeVars srcType =
  let nameToContent name constraints =
        maybe (FlexVar (Just name)) (\classes -> FlexSuper classes (Just name)) (classesOf constraints)

      makeVar name constraints =
        UF.fresh (Descriptor (nameToContent name constraints) rank noMark Nothing)
   in do
        flexVars <- Map.traverseWithKey makeVar freeVars
        MVector.modify pools (Map.elems flexVars ++) rank
        srcTypeToVar rank pools flexVars srcType

srcTypeToVar :: Int -> Pools -> Map.Map Name.Name Variable -> Can.Type -> IO Variable
srcTypeToVar rank pools flexVars srcType =
  let go = srcTypeToVar rank pools flexVars
   in case srcType of
        Can.TLambda argument result ->
          do
            argVar <- go argument
            resultVar <- go result
            register rank pools (Structure (Fun1 argVar resultVar))
        Can.TVar name ->
          return (flexVars ! name)
        Can.TType home name args ->
          do
            argVars <- traverse go args
            register rank pools (Structure (App1 home name argVars))
        Can.TRecord fields maybeExt ->
          do
            fieldVars <- traverse (srcFieldTypeToVar rank pools flexVars) fields
            extVar <-
              case maybeExt of
                Nothing -> register rank pools (emptyRecord1 Written)
                Just ext -> return (flexVars ! ext)
            register rank pools (Structure (Record1 fieldVars extVar))
        Can.TAlias home name args aliasType ->
          do
            argVars <- traverse (traverse go) args
            let body nominal vars tipe =
                  case tipe of
                    -- a nominal alias's record ends its row in the alias
                    -- (geng-lang @m4-refine-t1.md@ Dnene68)
                    Can.TRecord fields Nothing
                      | nominal ->
                          do
                            fieldVars <- traverse (srcFieldTypeToVar rank pools vars) fields
                            extVar <- register rank pools (emptyRecord1 (Refined home name))
                            register rank pools (Structure (Record1 fieldVars extVar))
                    _ ->
                      srcTypeToVar rank pools vars tipe
            aliasVar <-
              case aliasType of
                Can.Holey nominal tipe ->
                  body nominal (Map.fromList argVars) tipe
                Can.Filled nominal tipe ->
                  body nominal flexVars tipe

            register rank pools (Alias home name argVars aliasVar)

srcFieldTypeToVar :: Int -> Pools -> Map.Map Name.Name Variable -> Can.FieldType -> IO Variable
srcFieldTypeToVar rank pools flexVars (Can.FieldType _ srcTipe) =
  srcTypeToVar rank pools flexVars srcTipe

-- COPY

makeCopy :: Int -> Pools -> Variable -> IO Variable
makeCopy rank pools var =
  do
    copy <- makeCopyHelp rank pools var
    restore var
    return copy

makeCopyHelp :: Int -> Pools -> Variable -> IO Variable
makeCopyHelp maxRank pools variable =
  do
    (Descriptor content rank _ maybeCopy) <- UF.get variable

    case maybeCopy of
      Just copy ->
        return copy
      Nothing ->
        if rank /= noRank
          then return variable
          else do
            let makeDescriptor c = Descriptor c maxRank noMark Nothing
            copy <- UF.fresh $ makeDescriptor content
            MVector.modify pools (copy :) maxRank

            -- Link the original variable to the new variable. This lets us
            -- avoid making multiple copies of the variable we are instantiating.
            --
            -- Need to do this before recursively copying to avoid looping.
            UF.set variable $
              Descriptor content rank noMark (Just copy)

            -- Now we recursively copy the content of the variable.
            -- We have already marked the variable as copied, so we
            -- will not repeat this work or crawl this variable again.
            case content of
              Structure term ->
                do
                  newTerm <- traverseFlatType (makeCopyHelp maxRank pools) term
                  UF.set copy $ makeDescriptor (Structure newTerm)
                  return copy
              FlexVar _ ->
                return copy
              FlexSuper _ _ ->
                return copy
              RigidVar name ->
                do
                  UF.set copy $ makeDescriptor $ FlexVar (Just name)
                  return copy
              RigidSuper super name ->
                do
                  UF.set copy $ makeDescriptor $ FlexSuper super (Just name)
                  return copy
              Alias home name args realType ->
                do
                  newArgs <- mapM (traverse (makeCopyHelp maxRank pools)) args
                  newRealType <- makeCopyHelp maxRank pools realType
                  UF.set copy $ makeDescriptor (Alias home name newArgs newRealType)
                  return copy
              Error ->
                return copy

-- RESTORE

restore :: Variable -> IO ()
restore variable =
  do
    (Descriptor content _ _ maybeCopy) <- UF.get variable
    case maybeCopy of
      Nothing ->
        return ()
      Just _ ->
        do
          UF.set variable $ Descriptor content noRank noMark Nothing
          restoreContent content

restoreContent :: Content -> IO ()
restoreContent content =
  case content of
    FlexVar _ ->
      return ()
    FlexSuper _ _ ->
      return ()
    RigidVar _ ->
      return ()
    RigidSuper _ _ ->
      return ()
    Structure term ->
      case term of
        App1 _ _ args ->
          mapM_ restore args
        Fun1 arg result ->
          do
            restore arg
            restore result
        EmptyRecord1 _ ->
          return ()
        Record1 fields ext ->
          do
            mapM_ restore fields
            restore ext
    Alias _ _ args var ->
      do
        mapM_ (traverse restore) args
        restore var
    Error ->
      return ()

-- TRAVERSE FLAT TYPE

traverseFlatType :: (Variable -> IO Variable) -> FlatType -> IO FlatType
traverseFlatType f flatType =
  case flatType of
    App1 home name args ->
      liftM (App1 home name) (traverse f args)
    Fun1 a b ->
      liftM2 Fun1 (f a) (f b)
    EmptyRecord1 closure ->
      pure (EmptyRecord1 closure)
    Record1 fields ext ->
      liftM2 Record1 (traverse f fields) (f ext)
