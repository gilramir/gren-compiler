{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE Rank2Types #-}
{-# OPTIONS_GHC -Wall #-}

module Type.Unify
  ( Answer (..),
    unify,
  )
where

import Data.Bits ((.&.))
import Data.Map.Strict qualified as Map
import Data.Name qualified as Name
import Gren.ModuleName qualified as ModuleName
import Type.Class qualified as Class
import Type.Error qualified as Error
import Type.Occurs qualified as Occurs
import Type.Type as Type
import Type.UnionFind qualified as UF

-- UNIFY

data Answer
  = Ok [Variable]
  | Err [Variable] Error.Type Error.Type

unify :: Variable -> Variable -> IO Answer
unify v1 v2 =
  case guardedUnify v1 v2 of
    Unify k ->
      k (UState [] [] 0) onSuccess $ \(UState vars _ _) () ->
        do
          (t1, t2) <- Type.toErrorTypePair v1 v2
          -- A shared class (a closed alias's, `m4-compiler-ram.md` §CR7)
          -- is every mention's at once, so it is left as it is and only
          -- the other side becomes @Error@: each later mention is checked
          -- as it would be with a copy of its own.
          shared1 <- UF.isShared v1
          shared2 <- UF.isShared v2
          case (shared1, shared2) of
            (False, False) -> UF.union v1 v2 errorDescriptor
            (True, False) -> UF.set v2 errorDescriptor
            (False, True) -> UF.set v1 errorDescriptor
            (True, True) -> return ()
          return (Err vars t1 t2)

onSuccess :: UState -> () -> IO Answer
onSuccess (UState vars _ _) () =
  return (Ok vars)

errorDescriptor :: Descriptor
errorDescriptor =
  Descriptor Error noRank noMark Nothing

-- CPS UNIFIER

-- | What a unification carries along: the variables it made, and the pairs it
-- is unifying now, outermost last. Meeting a pair again while it is still being
-- unified means the two types are cyclic, and the pair is taken as equal for
-- that inner meeting, the way recursive types are compared coinductively. The
-- two are merged once their parts agree, and the let's occurs check then
-- reports the INFINITE TYPE. Before, the fields were unified before the merge
-- and the same pair was met again forever: two cyclic records grew the
-- compiler's memory until it was killed, with nothing printed (compiler#97,
-- elm/compiler#2241; geng-lang gren-open-issues.md §GI3, §GI9).
--
-- The pairs are searched only at depths that are powers of two, the third
-- field being the depth. Searching at every depth was quadratic in how deep a
-- type is: a function of 256 arguments is 256 nested arrows, and the scaling
-- gate's @source/arity@ series grew 9 times over a fourfold step. Searching at
-- 1, 2, 4, 8 … costs at most twice the depth in all. A cycle is still found:
-- an endless descent meets finitely many pairs, so past some depth its pairs
-- repeat with some period, and the next power of two past that depth and the
-- period finds its pair already on the stack.
data UState = UState [Variable] [(Variable, Variable)] !Int

newtype Unify a
  = Unify
      ( forall r.
        UState ->
        (UState -> a -> IO r) ->
        (UState -> () -> IO r) ->
        IO r
      )

instance Functor Unify where
  fmap func (Unify kv) =
    Unify $ \vars ok err ->
      let ok1 vars1 value =
            ok vars1 (func value)
       in kv vars ok1 err

instance Applicative Unify where
  pure a =
    Unify $ \vars ok _ ->
      ok vars a

  (<*>) (Unify kf) (Unify kv) =
    Unify $ \vars ok err ->
      let ok1 vars1 func =
            let ok2 vars2 value =
                  ok vars2 (func value)
             in kv vars1 ok2 err
       in kf vars ok1 err

  (*>) (Unify ka) (Unify kb) =
    Unify $ \vars ok err ->
      let ok1 vars1 _ = kb vars1 ok err
       in ka vars ok1 err

instance Monad Unify where
  (>>=) (Unify ka) callback =
    Unify $ \vars ok err ->
      let ok1 vars1 a =
            case callback a of
              Unify kb -> kb vars1 ok err
       in ka vars ok1 err

register :: IO Variable -> Unify Variable
register mkVar =
  Unify $ \(UState vars inProgress depth) ok _ ->
    do
      var <- mkVar
      ok (UState (var : vars) inProgress depth) var

mismatch :: Unify a
mismatch =
  Unify $ \vars _ err ->
    err vars ()

-- UNIFICATION HELPERS

data Context = Context
  { _first :: Variable,
    _firstDesc :: Descriptor,
    _second :: Variable,
    _secondDesc :: Descriptor
  }

reorient :: Context -> Context
reorient (Context var1 desc1 var2 desc2) =
  Context var2 desc2 var1 desc1

-- MERGE

merge :: Context -> Content -> Unify ()
merge (Context var1 (Descriptor _ rank1 _ _) var2 (Descriptor _ rank2 _ _)) content =
  Unify $ \vars ok _ ->
    ok vars
      =<< UF.union var1 var2 (Descriptor content (min rank1 rank2) noMark Nothing)

-- | Unifying with @Error@ succeeds and makes the other side @Error@ too, so
-- one mistake is reported once. A shared class is left as it is (§CR7):
-- making it @Error@ would make every mention of its alias accept anything.
mergeError :: Context -> Unify ()
mergeError context@(Context var1 _ var2 _) =
  Unify $ \vars ok err ->
    do
      shared1 <- UF.isShared var1
      shared2 <- UF.isShared var2
      if shared1 || shared2
        then ok vars ()
        else case merge context Error of
          Unify k -> k vars ok err

fresh :: Context -> Content -> Unify Variable
fresh (Context _ (Descriptor _ rank1 _ _) _ (Descriptor _ rank2 _ _)) content =
  register $
    UF.fresh $
      Descriptor content (min rank1 rank2) noMark Nothing

-- ACTUALLY UNIFY THINGS

guardedUnify :: Variable -> Variable -> Unify ()
guardedUnify left right =
  Unify $ \state@(UState vars inProgress depth) ok err ->
    do
      equivalent <- UF.equivalent left right
      again <-
        if depth .&. (depth - 1) == 0
          then anyM (meets left right) inProgress
          else return False
      if equivalent || again
        then ok state ()
        else do
          leftDesc <- UF.get left
          rightDesc <- UF.get right
          case actuallyUnify (Context left leftDesc right rightDesc) of
            Unify k ->
              k
                (UState vars ((left, right) : inProgress) (depth + 1))
                (\(UState vars1 _ _) () -> ok (UState vars1 inProgress depth) ())
                err

-- | Whether @(left, right)@ is the pair being unified, either way round.
meets :: Variable -> Variable -> (Variable, Variable) -> IO Bool
meets left right (a, b) =
  do
    sameA <- UF.equivalent left a
    sameB <- UF.equivalent right b
    if sameA && sameB
      then return True
      else do
        crossA <- UF.equivalent left b
        crossB <- UF.equivalent right a
        return (crossA && crossB)

anyM :: (a -> IO Bool) -> [a] -> IO Bool
anyM _ [] = return False
anyM p (x : xs) =
  do
    hit <- p x
    if hit then return True else anyM p xs

subUnify :: Variable -> Variable -> Unify ()
subUnify var1 var2 =
  guardedUnify var1 var2

actuallyUnify :: Context -> Unify ()
actuallyUnify context@(Context _ (Descriptor firstContent _ _ _) _ (Descriptor secondContent _ _ _)) =
  case firstContent of
    FlexVar _ ->
      unifyFlex context firstContent secondContent
    FlexSuper super _ ->
      unifyFlexSuper context super firstContent secondContent
    RigidVar _ ->
      unifyRigid context Nothing firstContent secondContent
    RigidSuper super _ ->
      unifyRigid context (Just super) firstContent secondContent
    Alias home name args realVar ->
      unifyAlias context home name args realVar secondContent
    Structure flatType ->
      unifyStructure context flatType firstContent secondContent
    Error ->
      -- If there was an error, just pretend it is okay. This lets us avoid
      -- "cascading" errors where one problem manifests as multiple message.
      mergeError context

-- UNIFY FLEXIBLE VARIABLES

unifyFlex :: Context -> Content -> Content -> Unify ()
unifyFlex context content otherContent =
  case otherContent of
    Error ->
      mergeError context
    FlexVar maybeName ->
      merge context $
        case maybeName of
          Nothing ->
            content
          Just _ ->
            otherContent
    FlexSuper _ _ ->
      merge context otherContent
    RigidVar _ ->
      merge context otherContent
    RigidSuper _ _ ->
      merge context otherContent
    Alias _ _ _ _ ->
      merge context otherContent
    Structure _ ->
      merge context otherContent

-- UNIFY RIGID VARIABLES

unifyRigid :: Context -> Maybe Class.Classes -> Content -> Content -> Unify ()
unifyRigid context maybeClasses content otherContent =
  case otherContent of
    FlexVar _ ->
      merge context content
    FlexSuper wanted _ ->
      case maybeClasses of
        Just have ->
          if Class.entailedBy have wanted
            then merge context content
            else mismatch
        Nothing ->
          mismatch
    RigidVar _ ->
      mismatch
    RigidSuper _ _ ->
      mismatch
    Alias _ _ _ _ ->
      mismatch
    Structure _ ->
      mismatch
    Error ->
      mergeError context

-- UNIFY SUPER VARIABLES

unifyFlexSuper :: Context -> Class.Classes -> Content -> Content -> Unify ()
unifyFlexSuper context classes content otherContent =
  case otherContent of
    Structure flatType ->
      unifyFlexSuperStructure context classes flatType
    RigidVar _ ->
      mismatch
    RigidSuper have _ ->
      if Class.entailedBy have classes
        then merge context otherContent
        else mismatch
    FlexVar _ ->
      merge context content
    FlexSuper otherClasses _ ->
      -- Everything both sides demand. The old enum had one slot, so this was a
      -- 4×4 table computing a meet and a fourth constructor naming the one
      -- pair that had no single answer; a set makes it a union and the
      -- constructor unnecessary (`Type.Class`).
      --
      -- The union can be a set no type satisfies — `number` and `appendable`
      -- have nothing in common — where the enum simply had no constructor for
      -- it and reported the mismatch here. So the check is made here too,
      -- deliberately: a variable that can never be satisfied is wrong where it
      -- is created, not wherever it happens to meet a structure later.
      let merged = Class.union classes otherClasses
       in if not (Class.inhabited merged)
            then mismatch
            else
              -- Keep whichever side the union turned out to be, so that its
              -- name comes along: a variable the author called `number` stays
              -- `number` in every message about it. Only a union strictly
              -- larger than both sides is nameless, which is what the old
              -- table did when it reached for `CompAppend`.
              if merged == classes
                then merge context content
                else
                  if merged == otherClasses
                    then merge context otherContent
                    else merge context (Type.unnamedFlexSuper merged)
    Alias _ _ _ realVar ->
      subUnify (_first context) realVar
    Error ->
      mergeError context

unifyFlexSuperStructure :: Context -> Class.Classes -> FlatType -> Unify ()
unifyFlexSuperStructure context classes flatType =
  case flatType of
    App1 home name [] ->
      if all (\c -> Class.admitsAtom c home name) (Class.toList classes)
        then merge context (Structure flatType)
        else mismatch
    App1 home name [variable] | home == ModuleName.array && name == Name.array ->
      -- Every class in the set has to admit an `Array`, and what it costs the
      -- element is the class's own obligation — `Ord` again for `Ord`, nothing
      -- for `Appendable`. Collecting the obligations across the set is what
      -- the old `Comparable`/`CompAppend` duplication was doing by hand.
      case traverse Class.arrayObligations (Class.toList classes) of
        Nothing ->
          mismatch
        Just obligations ->
          case Class.fromList (concat obligations) of
            Nothing ->
              merge context (Structure flatType)
            Just elementClasses ->
              do
                comparableOccursCheck context
                unifyElementRecursive elementClasses variable
                merge context (Structure flatType)
    _ ->
      mismatch

-- TODO: is there some way to avoid doing this?
-- Do type classes require occurs checks?
comparableOccursCheck :: Context -> Unify ()
comparableOccursCheck (Context _ _ var _) =
  Unify $ \vars ok err ->
    do
      hasOccurred <- Occurs.occurs var
      if hasOccurred
        then err vars ()
        else ok vars ()

unifyElementRecursive :: Class.Classes -> Variable -> Unify ()
unifyElementRecursive classes var =
  do
    compVar <- register $
      do
        (Descriptor _ rank _ _) <- UF.get var
        UF.fresh $ Descriptor (Type.unnamedFlexSuper classes) rank noMark Nothing
    guardedUnify compVar var

-- UNIFY ALIASES

unifyAlias :: Context -> ModuleName.Canonical -> Name.Name -> [(Name.Name, Variable)] -> Variable -> Content -> Unify ()
unifyAlias context home name args realVar otherContent =
  case otherContent of
    FlexVar _ ->
      merge context (Alias home name args realVar)
    FlexSuper _ _ ->
      subUnify realVar (_second context)
    RigidVar _ ->
      subUnify realVar (_second context)
    RigidSuper _ _ ->
      subUnify realVar (_second context)
    Alias otherHome otherName otherArgs otherRealVar ->
      if name == otherName && home == otherHome
        then Unify $ \vars ok err ->
          let ok1 vars1 () =
                case merge context otherContent of
                  Unify k ->
                    k vars1 ok err
           in unifyAliasArgs vars context args otherArgs ok1 err
        else subUnify realVar otherRealVar
    Structure _ ->
      subUnify realVar (_second context)
    Error ->
      mergeError context

unifyAliasArgs :: UState -> Context -> [(Name.Name, Variable)] -> [(Name.Name, Variable)] -> (UState -> () -> IO r) -> (UState -> () -> IO r) -> IO r
unifyAliasArgs vars context args1 args2 ok err =
  case args1 of
    (_, arg1) : others1 ->
      case args2 of
        (_, arg2) : others2 ->
          case subUnify arg1 arg2 of
            Unify k ->
              k
                vars
                (\vs () -> unifyAliasArgs vs context others1 others2 ok err)
                (\vs () -> unifyAliasArgs vs context others1 others2 err err)
        _ ->
          err vars ()
    [] ->
      case args2 of
        [] ->
          ok vars ()
        _ ->
          err vars ()

-- UNIFY STRUCTURES

unifyStructure :: Context -> FlatType -> Content -> Content -> Unify ()
unifyStructure context flatType content otherContent =
  case otherContent of
    FlexVar _ ->
      merge context content
    FlexSuper super _ ->
      unifyFlexSuperStructure (reorient context) super flatType
    RigidVar _ ->
      mismatch
    RigidSuper _ _ ->
      mismatch
    Alias _ _ _ realVar ->
      subUnify (_first context) realVar
    Structure otherFlatType ->
      case (flatType, otherFlatType) of
        (App1 home name args, App1 otherHome otherName otherArgs) | home == otherHome && name == otherName ->
          Unify $ \vars ok err ->
            let ok1 vars1 () =
                  case merge context otherContent of
                    Unify k ->
                      k vars1 ok err
             in unifyArgs vars context args otherArgs ok1 err
        (Fun1 arg1 res1, Fun1 arg2 res2) ->
          do
            subUnify arg1 arg2
            subUnify res1 res2
            merge context otherContent
        (EmptyRecord1 closure1, EmptyRecord1 closure2) ->
          -- where two closed records came from (geng-lang
          -- @m4-refine-t1.md@ Dnene68): a literal is whatever it meets, a
          -- record written out is never a nominal alias's, and two nominal
          -- aliases are two types
          case meetClosures closure1 closure2 of
            Just closure -> merge context (Structure (EmptyRecord1 closure))
            Nothing -> mismatch
        (Record1 fields ext, EmptyRecord1 _)
          | Map.null fields ->
              subUnify ext (_second context)
        (EmptyRecord1 _, Record1 fields ext)
          | Map.null fields ->
              subUnify (_first context) ext
        (Record1 fields1 ext1, Record1 fields2 ext2) ->
          Unify $ \vars ok err ->
            do
              structure1 <- gatherFields fields1 ext1
              structure2 <- gatherFields fields2 ext2
              case unifyRecord context structure1 structure2 of
                Unify k ->
                  k vars ok err
        _ ->
          mismatch
    Error ->
      mergeError context

-- UNIFY ARGS

unifyArgs :: UState -> Context -> [Variable] -> [Variable] -> (UState -> () -> IO r) -> (UState -> () -> IO r) -> IO r
unifyArgs vars context args1 args2 ok err =
  case args1 of
    arg1 : others1 ->
      case args2 of
        arg2 : others2 ->
          case subUnify arg1 arg2 of
            Unify k ->
              k
                vars
                (\vs () -> unifyArgs vs context others1 others2 ok err)
                (\vs () -> unifyArgs vs context others1 others2 err err)
        _ ->
          err vars ()
    [] ->
      case args2 of
        [] ->
          ok vars ()
        _ ->
          err vars ()

-- UNIFY RECORDS

unifyRecord :: Context -> RecordStructure -> RecordStructure -> Unify ()
unifyRecord context (RecordStructure fields1 ext1) (RecordStructure fields2 ext2) =
  let sharedFields = Map.intersectionWith (,) fields1 fields2
      uniqueFields1 = Map.difference fields1 fields2
      uniqueFields2 = Map.difference fields2 fields1
   in if Map.null uniqueFields1
        then
          if Map.null uniqueFields2
            then do
              subUnify ext1 ext2
              unifySharedFields context sharedFields Map.empty ext1
            else do
              subRecord <- fresh context (Structure (Record1 uniqueFields2 ext2))
              subUnify ext1 subRecord
              unifySharedFields context sharedFields Map.empty subRecord
        else
          if Map.null uniqueFields2
            then do
              subRecord <- fresh context (Structure (Record1 uniqueFields1 ext1))
              subUnify subRecord ext2
              unifySharedFields context sharedFields Map.empty subRecord
            else do
              let otherFields = Map.union uniqueFields1 uniqueFields2
              ext <- fresh context Type.unnamedFlexVar
              sub1 <- fresh context (Structure (Record1 uniqueFields1 ext))
              sub2 <- fresh context (Structure (Record1 uniqueFields2 ext))
              subUnify ext1 sub2
              subUnify sub1 ext2
              unifySharedFields context sharedFields otherFields ext

unifySharedFields :: Context -> Map.Map Name.Name (Variable, Variable) -> Map.Map Name.Name Variable -> Variable -> Unify ()
unifySharedFields context sharedFields otherFields ext =
  do
    matchingFields <- Map.traverseMaybeWithKey unifyField sharedFields
    if Map.size sharedFields == Map.size matchingFields
      then merge context (Structure (Record1 (Map.union matchingFields otherFields) ext))
      else mismatch

unifyField :: Name.Name -> (Variable, Variable) -> Unify (Maybe Variable)
unifyField _ (actual, expected) =
  Unify $ \vars ok _ ->
    case subUnify actual expected of
      Unify k ->
        k
          vars
          (\vs () -> ok vs (Just actual))
          (\vs () -> ok vs Nothing)

-- GATHER RECORD STRUCTURE

data RecordStructure = RecordStructure
  { _fields :: Map.Map Name.Name Variable,
    _extension :: Variable
  }

gatherFields :: Map.Map Name.Name Variable -> Variable -> IO RecordStructure
gatherFields fields variable =
  do
    (Descriptor content _ _ _) <- UF.get variable
    case content of
      Structure (Record1 subFields subExt) ->
        gatherFields (Map.union fields subFields) subExt
      Alias _ _ _ var ->
        -- TODO may be dropping useful alias info here
        gatherFields fields var
      _ ->
        return (RecordStructure fields variable)


-- | Two closed records' ends met: 'Nothing' when they cannot be one.
meetClosures :: Closure -> Closure -> Maybe Closure
meetClosures a b =
  case (a, b) of
    (Born, other) -> Just other
    (other, Born) -> Just other
    (Written, Written) -> Just Written
    (Refined h1 n1, Refined h2 n2) | h1 == h2 && n1 == n2 -> Just a
    _ -> Nothing
