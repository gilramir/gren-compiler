-- | What a build owes the two checkers, and what it stages for them
-- (geng-lang @m4-refine.md@ §RF27, §RF36, D845, D874; @m4-own.md@ §OW26,
-- D957): which modules the refinement checker walks ('owing'), what of the
-- rest it reads ('checkerReads'), and the ownership checker's stage
-- ('ownStage'). Split from "Generate" whole, so that what owes a check has
-- one home (review-2026-11-21 §8.2).
module Generate.Owing
  ( owesCheck,
    coreProved,
    owing,
    checkerReads,
    ownStage,
  )
where

import Control.Monad (forM, forM_, unless)
import Core.AST qualified as Core
import Core.Dump qualified as Dump
import Core.Erase qualified as Erase
import Core.Refs qualified as Refs
import Core.Wire qualified as Wire
import Data.ByteString qualified as BS
import Data.ByteString.Builder qualified as B
import Data.ByteString.UTF8 qualified as BS_UTF8
import Data.List qualified as List
import Data.Map qualified as Map
import Data.Maybe qualified as Maybe
import Data.Set qualified as Set
import Directories qualified as Dirs
import Gren.Fingerprint qualified as FP
import Gren.ModuleName qualified as ModuleName
import Gren.Package qualified as Pkg
import System.Directory qualified as Dir
import System.Environment qualified as Env
import System.FilePath (takeDirectory, (<.>), (</>))

-- | Whether a module outside @core@ has a signature or calls a refined function,
-- which is what the checker checks (geng-lang @m4-refine.md@ §RF27, D845).
-- A function is refined here when a caller is asked something (D853): one
-- whose predicates are all facts given to its caller, as @Array.pushLast@'s
-- result is, owes a calling module nothing.
--
-- @core@'s own goals are not checked in a build when it is the @core@ the
-- gate proved ('coreProved'). @core@ is the compiler's, at the version beside
-- it that no manifest may ask for (D307), so its goals are the same in every
-- program, and @harness/refine.py@ holds every one of them. Checking them
-- here would cut every build, since every program has @core@. A @core@ that
-- is not the one proved owes as any other package does (@withCore@), which is
-- what makes an edit to it, or a copy of it, checked (review-2026-11-21 R16).
owesCheck :: Bool -> Map.Map ModuleName.Canonical Core.Module -> Bool
owesCheck withCore cores =
  not (Map.null (owing withCore cores))

-- | Whether a build's @core@ is the one @harness/refine.py@'s @core@ case
-- last proved (review-2026-11-21 R16, geng-lang @m4-refine-wrap.md@ §WR94):
-- its fingerprint ('Gren.Details.packageFingerprints', every byte of every
-- source) is a line of @core-proved@ beside the running binary, which the
-- case writes when it passes and which is shipped with the binary. No record,
-- or one naming another @core@, is not proved. A build with no @core@ among
-- its dependencies, @core@ itself, has none to prove.
coreProved :: Maybe FP.Fingerprint -> IO Bool
coreProved maybePrint =
  case maybePrint of
    Nothing -> return True
    Just printed ->
      do
        exe <- Env.getExecutablePath
        let record = takeDirectory exe </> "core-proved"
        exists <- Dir.doesFileExist record
        if not exists
          then return False
          else do
            text <- BS.readFile record
            return (FP.toHex printed `elem` map (filter (/= '\r')) (lines (BS_UTF8.toString text)))

-- | The modules 'owesCheck' finds owing, which are the modules the checker
-- walks (@Geng.Refine.Check.checkWith@ without @GENG_REFINE_EVERY_MODULE@).
owing :: Bool -> Map.Map ModuleName.Canonical Core.Module -> Map.Map ModuleName.Canonical Core.Module
owing withCore cores =
  Map.filter owes cores
  where
    modules = Map.elems cores
    refined =
      Set.fromList
        [ Core.QualName (Core._moduleName m) name
        | m <- modules,
          let tops = Set.fromList [Core._binderName (Core._bindBinder b) | b <- Core._moduleDefs m],
          Core.Signature binder named <- Core._moduleSignatures m,
          any asks named,
          let name = Core._binderName binder,
          Set.member name tops
        ]
    -- A predicate the caller is asked to show, as the checker's @requires@
    -- reads it: an odd number of argument steps (D853).
    asks n =
      Maybe.isJust (Core._namedPredicate n)
        && odd (length [() | Core.StepArg _ <- Core._namedPath n])
    -- A signature whose names only say @taken@ (geng-lang @m4-own.md@ D920)
    -- asks the refinement checker nothing.
    refines sig = any (Maybe.isJust . Core._namedPredicate) (Core._sigNamed sig)
    -- Each constructor with a contract (geng-lang @m4-refine-t1.md@ TO13),
    -- which asks its argument of whoever applies it.
    contracted = Set.fromList (concatMap ctorContracts modules)
    -- Each record alias's invariant (geng-lang @m4-refine-t1.md@ TO17),
    -- asked of every record of its shape built or updated, and of an update
    -- of an open record writing one of its fields: such a module is walked.
    -- shapes compared as records: lowering names a record written as its
    -- alias (TO31), and Dnene22's rule here is by shape until Dnene67's
    -- checker replaces it
    invariantShapes = [Erase.eraseType (Core._aliasType a) | m <- modules, a <- Core._moduleAliases m, holdsInvariant a]
    invariantFields = Set.fromList [f | t <- invariantShapes, Core.TRecord fields _ <- [t], (f, _) <- fields]
    writesInvariant (t, written) =
      case t of
        Core.TRecord _ Nothing -> Erase.eraseType t `elem` invariantShapes
        _ -> any (`Set.member` invariantFields) written
    -- A top-level value of another package whose type names an invariant's
    -- shape: what it gives or takes crosses into a module that may see the
    -- invariant, and is asked there (geng-lang m4-refine-t1.md TO18.3).
    shapedValues =
      Set.fromList
        [ Core.QualName (Core._moduleName m) (Core._binderName (Core._bindBinder b))
        | not (null invariantShapes),
          m <- modules,
          b <- Core._moduleDefs m,
          any (`elem` invariantShapes) (recordsIn (Erase.eraseType (Core._binderType (Core._bindBinder b))))
        ]
    crossesFrom m q =
      Set.member q shapedValues && ModuleName._package (Core._qnHome q) /= ModuleName._package (Core._moduleName m)
    owes m =
      (withCore || ModuleName._package (Core._moduleName m) /= Pkg.core)
        && ( any refines (Core._moduleSignatures m)
               -- a `meant` is held to being a fallback's value (geng-lang
               -- m4-refine-t1.md TO23, Dnene55), so its module is walked
               || not (null (Core._moduleMeant m))
               || any (not . Set.disjoint refined . Refs._refGlobals . Refs.refsIn . Core._bindValue) (Core._moduleDefs m)
               || any (not . Set.disjoint contracted . Refs._refCtors . Refs.refsIn . Core._bindValue) (Core._moduleDefs m)
               || (not (null invariantShapes) && any (any writesInvariant . Refs.recordWrites . Core._bindValue) (Core._moduleDefs m))
               || (not (Set.null shapedValues) && any (any (crossesFrom m) . Set.toList . Refs._refGlobals . Refs.refsIn . Core._bindValue) (Core._moduleDefs m))
           )

-- | Whether a record alias says something of every record of its shape: an
-- invariant (geng-lang @m4-refine-t1.md@ TO17), or an element refinement on
-- one of its fields (@m4-refine-wrap.md@ §WR32), which the checker asks
-- wherever such a record is built and assumes wherever one is read, as it
-- does an invariant. Reading the first alone left a module whose only
-- obligation is a field's elements unwalked (review-2026-11-21 R3).
holdsInvariant :: Core.Alias -> Bool
holdsInvariant a =
  Maybe.isJust (Core._aliasInvariant a) || not (null (Core._aliasElements a))

-- | Every closed record type in a type, itself among them.
recordsIn :: Core.Type -> [Core.Type]
recordsIn t =
  case t of
    Core.TVar _ -> []
    Core.TCon _ args -> concatMap recordsIn args
    Core.TFun args result -> concatMap recordsIn (result : args)
    Core.TRecord fields row -> [t | Maybe.isNothing row] ++ concatMap (recordsIn . snd) fields
    Core.TForall _ _ body -> recordsIn body

-- | The constructors of a module that carry a contract (geng-lang
-- @m4-refine-t1.md@ TO13).
ctorContracts :: Core.Module -> [Core.QualName]
ctorContracts m =
  [Core._ctorName c | d <- Core._moduleData m, c <- Core._dataCtors d, Maybe.isJust (Core._ctorRefinement c) || not (null (Core._ctorElements c))]

-- | What the checker reads of a program (geng-lang @m4-refine.md@ §RF36,
-- D874): the modules it walks in full, and of every other module only the
-- top-level definitions those name, each with its signature, closed over the
-- names the signatures' predicates read. The checker reads another module's
-- definition only at a reference, as a signature, an @Int@ or array literal
-- (D835) or a primitive's wrapper, so the rest of the program is decoding it
-- would not use. A module none of whose definitions is named is not written.
checkerReads :: Map.Map ModuleName.Canonical Core.Module -> Map.Map ModuleName.Canonical Core.Module
checkerReads cores =
  Map.union walked (Map.mapMaybe cut others)
  where
    walked = owing False cores
    others = Map.difference cores walked
    refsOf = Refs._refGlobals . Refs.refsIn
    predicateRefs sig =
      Set.unions [refsOf p | n <- Core._sigNamed sig, Just p <- [Core._namedPredicate n]]
    -- The constructors the walked modules apply or match, and the contracts
    -- of those that have one (geng-lang @m4-refine-t1.md@ TO13): a module
    -- holding one is kept, and what its predicate reads.
    ctorsUsed = Set.unions [Refs._refCtors (Refs.refsIn (Core._bindValue b)) | m <- Map.elems walked, b <- Core._moduleDefs m]
    usedContracts =
      [ p
      | m <- Map.elems cores,
        d <- Core._moduleData m,
        c <- Core._dataCtors d,
        Set.member (Core._ctorName c) ctorsUsed,
        n <- Maybe.maybeToList (Core._ctorRefinement c) ++ Core._ctorElements c,
        Just p <- [Core._namedPredicate n]
      ]
    -- Each record alias's invariant (geng-lang @m4-refine-t1.md@ TO17), which
    -- the checker asks and knows wherever a record of its shape is: what its
    -- predicate reads is kept, and so is the module declaring it.
    invariantPredicates =
      [ p
      | m <- Map.elems cores,
        a <- Core._moduleAliases m,
        n <- Maybe.maybeToList (Core._aliasInvariant a) ++ map Core._feNamed (Core._aliasElements a),
        Just p <- [Core._namedPredicate n]
      ]
    declaresInvariant m = any holdsInvariant (Core._moduleAliases m)
    -- The reasons the walked modules' `meant`s name (geng-lang
    -- m4-refine-t1.md TO23, TO24): a module declaring one is kept, for its
    -- words and for its type's other constructors.
    reasonsUsed = Set.fromList [Core._meantReason x | m <- Map.elems walked, x <- Core._moduleMeant m]
    declaresReason m = any (any ((`Set.member` reasonsUsed) . Core._ctorName) . Core._dataCtors) (Core._moduleData m)
    start =
      Set.unions
        ( [refsOf (Core._bindValue b) | m <- Map.elems walked, b <- Core._moduleDefs m]
            ++ [predicateRefs sig | m <- Map.elems walked, sig <- Core._moduleSignatures m]
            ++ map refsOf usedContracts
            ++ map refsOf invariantPredicates
        )
    topSignatures =
      Map.fromList
        [ (Core.QualName (Core._moduleName m) (Core._binderName (Core._sigBinder sig)), sig)
        | m <- Map.elems others,
          let binders = map Core._bindBinder (Core._moduleDefs m),
          sig <- Core._moduleSignatures m,
          Core._sigBinder sig `elem` binders
        ]
    -- A measure's body, which the checker unfolds where a predicate calls
    -- it, and so what the body calls (geng-lang @m4-refine-t1.md@ TO14).
    measureBodies =
      Map.fromList
        [ (q, refsOf (Core._bindValue b))
        | m <- Map.elems others,
          let home = Core._moduleName m,
          b <- Core._moduleDefs m,
          let q = Core.QualName home (Core._binderName (Core._bindBinder b)),
          q `elem` Core._moduleMeasures m
        ]
    close seen frontier
      | Set.null frontier = seen
      | otherwise =
          let seen' = Set.union seen frontier
              next =
                Set.unions
                  ( [predicateRefs sig | q <- Set.toList frontier, Just sig <- [Map.lookup q topSignatures]]
                      ++ [refs | q <- Set.toList frontier, Just refs <- [Map.lookup q measureBodies]]
                  )
           in close seen' (Set.difference next seen')
    needed = close Set.empty start
    cut m =
      let home = Core._moduleName m
          named q = Set.member q needed
          kept = [b | b <- Core._moduleDefs m, named (Core.QualName home (Core._binderName (Core._bindBinder b)))]
          binders = map Core._bindBinder kept
       in if null kept && not (any (`Set.member` ctorsUsed) (ctorContracts m)) && not (declaresInvariant m) && not (declaresReason m)
            then Nothing
            else
              Just
                m
                  { Core._moduleDefs = kept,
                    Core._moduleDefsRec = filter (not . null) (map (filter named) (Core._moduleDefsRec m)),
                    Core._moduleExports = filter named (Core._moduleExports m),
                    Core._moduleInline = filter named (Core._moduleInline m),
                    Core._moduleMeasures = filter named (Core._moduleMeasures m),
                    Core._moduleCandidates = filter named (Core._moduleCandidates m),
                    Core._moduleExterns = filter (named . Core.QualName home . Core._binderName . Core._externBinder) (Core._moduleExterns m),
                    Core._moduleSignatures = [sig | sig <- Core._moduleSignatures m, Core._sigBinder sig `elem` binders],
                    -- the ownership checker's, which the refinement checker does not read
                    Core._moduleTyped = []
                  }

-- | What the ownership checker reads (geng-lang @m4-own.md@ §OW26, D957):
-- @ownership/manifest@, a line for each module of the build with the key of
-- its record, and in @ownership/@ the Core of every module that has none.
--
-- A record is a module's check, kept by the CLI under
-- @$GENG_HOME/<artifact key>/ownership/<checker>/@, where the checker is the
-- fingerprint of the CLI's own script (@GENG_OWN_CHECKER@ names it). A
-- dependency's key is that, the dependency set's fingerprint, which covers
-- every package's version and every byte of its sources, and the module's
-- name; a module of the project's adds the
-- fingerprint of every project module's encoded Core, so an edit to any of
-- them checks all of them again and no dependency. A module whose record is
-- there is not encoded or written, which is the build a cache saves (D958).
-- Without @GENG_OWN_CHECKER@ there are no keys, and every module is staged.
ownStage :: FP.Fingerprint -> Set.Set ModuleName.Canonical -> Map.Map ModuleName.Canonical Core.Module -> FilePath -> IO ()
ownStage depsPrint own cores dir =
  do
    let target = dir </> "ownership"
    Dir.createDirectoryIfMissing True target
    checker <- Env.lookupEnv "GENG_OWN_CHECKER"
    records <-
      case checker of
        Just path
          | path /= "" ->
              do
                script <- BS.readFile path
                home <- Dirs.getGengHome
                let checkerPrint = FP.ofBytes script
                return (Just (home </> Dirs.artifactKey </> "ownership" </> FP.toName checkerPrint, checkerPrint))
        _ -> return Nothing
    let encoded = Map.mapWithKey encodeOne cores
        ownPrint =
          List.foldl'
            (\acc home -> maybe acc (\bs -> FP.bytes bs (FP.chars (nameChars home) acc)) (Map.lookup home encoded))
            FP.empty
            (Set.toAscList own)
        keyOf checkerPrint home =
          FP.toName (FP.chars (nameChars home) (FP.fingerprint (if Set.member home own then ownPrint else FP.empty) (FP.fingerprint depsPrint checkerPrint)))
    rows <-
      forM (Map.keys cores) $ \home ->
        case records of
          Nothing -> return (home, Nothing, False)
          Just (recordDir, checkerPrint) ->
            do
              let key = keyOf checkerPrint home
              present <- Dir.doesFileExist (recordDir </> key <.> "facts")
              return (home, Just key, present)
    forM_ rows $ \(home, _, present) ->
      unless present (maybe (return ()) (Dump.writeWire target home . B.byteString) (Map.lookup home encoded))
    BS.writeFile (target </> "manifest") $
      BS_UTF8.fromString $
        unlines $
          ("records\t" ++ maybe "" fst records)
            : [ List.intercalate "\t" [Pkg.toChars pkg, ModuleName.toChars modul, maybe "-" id key, if present then "present" else "absent"]
              | (ModuleName.Canonical pkg modul, key, present) <- rows
              ]
  where
    nameChars (ModuleName.Canonical pkg modul) = Pkg.toChars pkg ++ " " ++ ModuleName.toChars modul
    encodeOne home core =
      case Wire.encode core of
        Left problems -> error (unlines (("Core.Wire: " ++ ModuleName.toChars (ModuleName._module home)) : problems))
        Right bytes -> bytes
