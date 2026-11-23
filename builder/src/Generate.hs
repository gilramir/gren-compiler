module Generate
  ( Mode (..),
    Shape (..),
    Request (..),
    make,
    refinementCut,
    packageCut,
    packageOwnStage,
    ExtSources,
    extSources,
  )
where

import Build qualified
import Control.Exception qualified as Exception
import Control.Monad (forM, forM_, unless)
import Core.AST qualified as Core
import Core.Dump qualified as Dump
import Core.Pass qualified as Pass
import Core.Pass.Inline qualified as Inline
import Core.Pretty qualified as Pretty
import Core.Program qualified as Program
import Core.Refs qualified as Refs
import Core.Stage qualified as Stage
import Core.Target qualified as Target
import Core.Whole qualified as Whole
import Core.Wire qualified as Wire
import Data.ByteString qualified as BS
import Data.ByteString.Builder qualified as B
import Data.ByteString.Char8 qualified as BSC
import Data.ByteString.UTF8 qualified as BS_UTF8
import Data.List qualified as List
import Data.Map qualified as Map
import Data.Maybe qualified as Maybe
import Data.Name qualified as N
import Data.NonEmptyList qualified as NE
import Data.Set qualified as Set
import Data.Utf8 qualified as Utf8
import Directories qualified as Dirs
import Core.Erase qualified as Erase
import Generate.CoreJS qualified as CoreJS
import Generate.Html qualified as Html
import Generate.Mode qualified as Mode
import Generate.Node qualified as Node
import Generate.SourceMap qualified as SourceMap
import Gren.Details qualified as Details
import Gren.Fingerprint qualified as FP
import Gren.Kernel qualified as K
import Gren.ModuleName qualified as ModuleName
import Gren.Outline qualified as Outline
import Gren.Package qualified as Pkg
import Gren.Platform qualified as Platform
import Nitpick.Debug qualified as Nitpick
import Reporting.Exit qualified as Exit
import Reporting.Task qualified as Task
import System.Directory qualified as Dir
import System.Environment qualified as Env
import System.FilePath ((<.>), (</>))
import System.FilePath qualified as FilePath
import System.IO qualified as IO
import Prelude hiding (cycle, print)

-- GENERATORS

type Task a =
  Task.Task Exit.Generate a

-- | What "Make" asks of a build besides the program: whether it is
-- @--optimize@d, the file it is to be, and the modules' source text when it
-- wants a source map.
data Request = Request
  { _requestMode :: Mode,
    _requestShape :: Shape,
    _requestSources :: Maybe (Map.Map ModuleName.Canonical String)
  }

data Mode = Dev | Prod

-- | The file a build writes, as "Make" chose it from the platform and the
-- output: the program on its own, or wrapped to be run by @node@ or loaded in a
-- page, with the one @main@ the wrapper starts.
data Shape
  = Bare
  | NodeScript ModuleName.Raw
  | -- | A script a page loads, which starts its @main@ when it runs (D1092).
    BrowserScript ModuleName.Raw
  | HtmlPage ModuleName.Raw

-- | The Core a build has made by the time a backend is asked, each stage run
-- once (@m2-seam.md@ §DS5 item 3).
--
-- §DS3 hands a backend the /passed/ Core, before 'Program.chooseExterns' and
-- 'Program.link', which are the backend's own. The front end's is here for the
-- reports: @GENG_DUMP_LINK@ and @GENG_DUMP_PRIMS@ describe both links, the one
-- before the passes and the one the build emits, so that what a pass did to a
-- program is visible in the diff (D380, §DS6.5).
--
-- A build resumed from a @passed:dir@ stage was handed one Core and has the
-- same map in both fields: it did not run the passes, and has nothing from
-- before them to report ("Core.Stage", §DS6.6).
data Cores = Cores
  { _coresFront :: Map.Map ModuleName.Canonical Core.Module,
    _coresPassed :: Map.Map ModuleName.Canonical Core.Module
  }

-- | A code generator, and what it makes of a build that has passed the target
-- gate (@m2-seam.md@ §DS5 item 2). The language it reads externs in is the
-- target's, 'Target.language'.
--
-- __What a backend is handed is a 'Whole.Program' and a 'Cores'__, which is
-- §DS3's list and is exactly what a @.corepb@ stage directory holds: the
-- modules, and the roots, target, mode and runtime that D378 put on the wire.
-- It was the 'Build.Artifacts' before, and the roots were recomputed from them
-- at each of the three link sites; a backend that reads its program from files
-- has no artifacts to recompute from.
newtype Backend = Backend
  { _backendEmit :: Details.Details -> ExtSources -> Whole.Program -> Cores -> Request -> Task B.Builder
  }

-- | The backend for each target. There is one: @js@'s.
backendFor :: Target.Target -> Maybe Backend
backendFor target =
  case target of
    Target.Js -> Just javaScript
    Target.Beam -> Nothing
    Target.Native -> Nothing
    Target.Wasm -> Nothing

-- | A build, as stages (§DS5 item 3): the target gate, @--optimize@'s refusal
-- of @Debug@, the front end's Core through the wire, the passes, and then the
-- target's backend.
--
-- Each stage runs once. 'programCore' and 'passed' used to be called again by
-- 'dumpCore', by the M1a C spike and by the link, so a dev build with dumps set put
-- the program through the wire three times and ran "Core.Pass" twice over.
--
-- __The stages can now be separate processes__ (§DS5 item 4). "Core.Stage"'s
-- two switches cut the line: @GENG_STAGE_WRITE@ stops the build after a stage
-- and writes its Core and its 'Whole.Program' to a directory, and
-- @GENG_STAGE_READ@ takes them from one instead of running the stages before
-- it. A stopped build has no output, which is what the 'Maybe' says, and
-- "Make" writes nothing for it.
--
-- The gate and @--optimize@'s check run in every process, resumed or not: they
-- are the driver's questions about the project, put to the modules this build
-- was given, and §DS3 keeps them out of the seam.
make :: Target.Target -> Details.Details -> ExtSources -> Build.Artifacts -> Request -> Task (Maybe B.Builder)
make target details sources artifacts request =
  do
    Task.io Stage.checkPlan
    backend <- checkTarget target details artifacts
    case _requestMode request of
      Dev -> return ()
      Prod -> checkForDebugUses artifacts
    case Stage.readFrom of
      Just (Stage.Passed, dir) ->
        do
          (whole, passedCores) <- resumed target details artifacts request dir
          emit backend details sources whole (Cores passedCores passedCores) request
      Just (Stage.Front, dir) ->
        do
          (whole, front) <- resumed target details artifacts request dir
          afterFront backend details sources whole front request
      Nothing ->
        do
          front <- Task.io (programCore details artifacts)
          dumpProgramCore front
          let whole = wholeProgram target details artifacts request front
          checkRoots whole front
          case Stage.writeTo of
            Just (Stage.Front, dir) -> Task.io (Stage.write dir whole front) >> return Nothing
            _ -> afterFront backend details sources whole front request

-- | Whether a build goes on past its modules, as the refinement checker needs
-- (geng-lang @m4-refine.md@ §RF24, D833).
--
-- The checker is a Geng program the CLI runs (D826), so a program with a
-- module outside @core@ that has a signature or calls a refined function, a
-- dependency's among them, is built in two processes ('owesCheck', D845). The CLI's first asks with @GENG_REFINE_STAGE=dir@: every module's
-- Core goes to that directory as @GENG_DUMP_WIRE@ writes it, and the build stops
-- with nothing written. The CLI checks it and either refuses the program or asks
-- again with @GENG_REFINE_CHECKED@, and this build goes on as one with no
-- refinements does. A program with none is built in one process, and the cut
-- costs it a look at each module's signature table and references.
--
-- __With @GENG_REFINE_HOLD@ the first run is the build__ (geng-lang
-- @m4-refine.md@ §RF37, D876). Once the stage is written it says so on its
-- standard output with 'stagedLine', and waits for one line on its standard
-- input: @go@ is the checker's proof, and the build goes on in this run as one
-- with @GENG_REFINE_CHECKED@ would; anything else, the input closed among it,
-- stops it with nothing written, as an unheld first run stops. The front end
-- is not run twice. The CLI's @make@ holds; @validate@, @bump@ and @diff@,
-- which run twice to compare versions (D855), do not.
--
-- Only what the checker reads is staged ('checkerReads', D874), unless a gate
-- asks for every module.
--
-- __Neither variable set is a refusal__, since nothing will check the program:
-- the binary run by itself, not by the CLI. @GENG_UNCHECKED_REFINEMENTS@ lets
-- it build anyway (D825), a development switch whose program has promises
-- nothing kept.
--
-- Here, before the output is chosen, rather than in 'make', because a build
-- with no @main@, a @--output=/dev/null@ one and a @beam@ library reach no
-- backend and would be built unchecked.
--
-- __With @GENG_BOOTSTRAP@ nothing is cut or checked__ (geng-lang
-- @m4-refine-wrap.md@ Dnene64): the first of @build_front_end.sh@'s
-- two builds of the front end, which the previous @app@ drives. Its checkers
-- read Core in the format it was built to read, and this binary may write a
-- newer one, so it would refuse a sound build. The second build, by the new
-- @app@ with every check, must give the same bundle byte for byte, so no
-- bundle replaces @app@ unchecked.
--
-- It is honored only for that build: its value must be the directory the
-- running binary is in, and the build must be run from there, the fork's
-- checkout, as @build_front_end.sh@ runs it (review-2026-11-21 R13). Anywhere
-- else it is ignored and the build is checked, and where it is honored a line
-- on stderr says the build was not.
refinementCut :: Details.Details -> Build.Artifacts -> Task Bool
refinementCut details artifacts@(Build.Artifacts pkg _ _ _) =
  do
    bootstrap <- Task.io bootstrapping
    if bootstrap
      then do
        Task.io (IO.hPutStrLn IO.stderr "UNCHECKED BUILD: GENG_BOOTSTRAP, the front end's first build, is neither refinement- nor ownership-checked")
        return True
      else refinementCutChecked details artifacts pkg

-- | Whether @GENG_BOOTSTRAP@ names this binary's own directory and the build
-- is run from it: @build_front_end.sh@'s first build and no other.
bootstrapping :: IO Bool
bootstrapping =
  do
    value <- Env.lookupEnv "GENG_BOOTSTRAP"
    case value of
      Just dir | dir /= "" -> do
        named <- Dir.canonicalizePath dir
        binary <- Dir.canonicalizePath . FilePath.takeDirectory =<< Env.getExecutablePath
        here <- Dir.canonicalizePath =<< Dir.getCurrentDirectory
        return (named == binary && here == binary)
      _ -> return False

refinementCutChecked :: Details.Details -> Build.Artifacts -> Pkg.Name -> Task Bool
refinementCutChecked details artifacts pkg =
  do
    cores <- Task.io (programCore details artifacts)
    let own = Set.fromList [ModuleName.Canonical pkg name | name <- Map.keys (ownCore artifacts)]
    -- A program is built only checked (geng-lang @m4-own.md@ D977): its
    -- builders are written in place, and one the checker would refuse can
    -- answer wrong. The CLI names its checker on every build it holds.
    held <- Task.io (or <$> mapM isSet ["GENG_OWN_CHECKER", "GENG_OWN_REPORT"])
    if held then return () else Task.throw Exit.GenerateOwnershipUnchecked
    cutAt "" (Details._fingerprint details) own cores
  where
    isSet name = maybe False (/= "") <$> Env.lookupEnv name

-- | The same cut for a package built as the project, from its exposed modules
-- rather than from a program's roots (geng-lang @m4-refine.md@ §RF30, D858,
-- D859): @geng make@ with no module named, and @geng package validate@, whose
-- Core goes to @sub@ under @GENG_REFINE_STAGE@ (@own@, beside D855's two
-- versions). The package's modules and every dependency's are written, as a
-- program's are, so the checker reads the signatures it calls.
packageCut :: FilePath -> Details.Details -> [Core.Module] -> Task Bool
packageCut sub details own =
  do
    let ownCores = Map.fromList [(Core._moduleName m, m) | m <- own]
    cores <- Task.io (throughWire (Map.union ownCores (Details.loadCores details)))
    cutAt sub (Details._fingerprint details) (Map.keysSet ownCores) cores

-- | A package built from its exposed modules, staged for the ownership
-- checker under @dir@ as a build's is ('ownStage'), with every dependency's
-- Core, so that the CLI can give each exposed value its facts: @geng docs@ and
-- the two versions @geng package diff@, @bump@ and @validate@ compare
-- (geng-lang @m4-own.md@ §OW33, D970, D972).
packageOwnStage :: Details.Details -> [Core.Module] -> FilePath -> IO ()
packageOwnStage details own dir =
  do
    let ownCores = Map.fromList [(Core._moduleName m, m) | m <- own]
    ownStage (Details._fingerprint details) (Map.keysSet ownCores) (Map.union ownCores (Details.loadCores details)) dir

cutAt :: FilePath -> FP.Fingerprint -> Set.Set ModuleName.Canonical -> Map.Map ModuleName.Canonical Core.Module -> Task Bool
cutAt sub depsPrint own cores =
  do
    stage <- Task.io (Env.lookupEnv "GENG_REFINE_STAGE")
    -- The ownership checker (geng-lang @m4-own.md@ §OW27, D963) checks every
    -- build: with @GENG_OWN_CHECKER@, which the CLI sets on every build it
    -- holds, or @GENG_OWN_REPORT@, a stage cuts every build and stages what
    -- has no record of its check ('ownStage', §OW26). Without a stage nothing
    -- would read it.
    ownReport <- Task.io (or <$> mapM isSet ["GENG_OWN_CHECKER", "GENG_OWN_REPORT"])
    let staging = maybe False (/= "") stage
    if not (owesCheck cores || (ownReport && staging))
      then return True
      else cutStaged sub depsPrint own cores stage ownReport
  where
    isSet name = maybe False (/= "") <$> Env.lookupEnv name

cutStaged :: FilePath -> FP.Fingerprint -> Set.Set ModuleName.Canonical -> Map.Map ModuleName.Canonical Core.Module -> Maybe FilePath -> Bool -> Task Bool
cutStaged sub depsPrint own cores stage ownReport =
  do
    afterCheck <- Task.io (isSet "GENG_REFINE_CHECKED")
    unchecked <- Task.io (isSet "GENG_UNCHECKED_REFINEMENTS")
    case stage of
      Just dir
        | dir /= "" ->
            do
              everything <- Task.io (or <$> mapM isSet ["GENG_REFINE_CORE", "GENG_REFINE_EVERY_MODULE"])
              let staged = if everything then cores else checkerReads cores
              let target = if null sub then dir else dir </> sub
              _ <- Task.io (roundTrip (Just target) staged)
              Task.io (if ownReport then ownStage depsPrint own cores target else return ())
              held <- Task.io (isSet "GENG_REFINE_HOLD")
              if held then Task.io awaitVerdict else return False
      _
        | afterCheck || unchecked -> return True
        | otherwise -> Task.throw Exit.GenerateRefinementsUnchecked
  where
    isSet name = maybe False (/= "") <$> Env.lookupEnv name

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

-- | The line a held first run writes when its stage is complete (D876): NUL
-- on each side, which no build's progress or report contains, and the CLI
-- leaves it out of what it shows.
stagedLine :: BS.ByteString
stagedLine =
  BSC.pack "\0geng-refine-staged\0\n"

-- | Say the stage is written, and wait for the CLI's verdict: 'True' is @go@.
-- The output before it is flushed first, so that the line follows it.
awaitVerdict :: IO Bool
awaitVerdict =
  do
    IO.hFlush IO.stdout
    BS.hPut IO.stdout stagedLine
    IO.hFlush IO.stdout
    answer <- Exception.try BSC.getLine :: IO (Either Exception.IOException BS.ByteString)
    return (answer == Right (BSC.pack "go"))

-- | Whether a module outside @core@ has a signature or calls a refined function,
-- which is what the checker checks (geng-lang @m4-refine.md@ §RF27, D845).
-- A function is refined here when a caller is asked something (D853): one
-- whose predicates are all facts given to its caller, as @Array.pushLast@'s
-- result is, owes a calling module nothing.
--
-- @core@'s own goals are not checked in a build. @core@ is the compiler's, at
-- the version beside it that no manifest may ask for (D307), so its goals are
-- the same in every program, and @harness/refine.py@ holds every one of them.
-- Checking them here would cut every build, since every program has @core@.
owesCheck :: Map.Map ModuleName.Canonical Core.Module -> Bool
owesCheck cores =
  not (Map.null (owing cores))

-- | The modules 'owesCheck' finds owing, which are the modules the checker
-- walks (@Geng.Refine.Check.checkWith@ without @GENG_REFINE_EVERY_MODULE@).
owing :: Map.Map ModuleName.Canonical Core.Module -> Map.Map ModuleName.Canonical Core.Module
owing cores =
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
      ModuleName._package (Core._moduleName m) /= Pkg.core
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
    walked = owing cores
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

-- | The passes, and then either a stop or the rest of the build.
afterFront :: Maybe Backend -> Details.Details -> ExtSources -> Whole.Program -> Map.Map ModuleName.Canonical Core.Module -> Request -> Task (Maybe B.Builder)
afterFront backend details sources whole front request =
  do
    passedCores <- Task.io (passed whole front)
    case Stage.writeTo of
      Just (Stage.Passed, dir) -> Task.io (Stage.write dir whole passedCores) >> return Nothing
      _ -> emit backend details sources whole (Cores front passedCores) request

-- | The C spike on a dev build, and then the backend.
--
-- __This is where a target with no backend is refused__, and not where the gate
-- runs, because a build that stops at a stage never reaches a backend and has
-- no business asking for one (@m2-seam.md@ §DS5, D382). The BEAM backend is a
-- Geng package outside this binary, and it is handed the directory
-- @GENG_STAGE_WRITE=passed:@ leaves; the gate above still runs in that process,
-- so D320 is asked of a @beam@ build exactly as it is of a @js@ one.
emit :: Maybe Backend -> Details.Details -> ExtSources -> Whole.Program -> Cores -> Request -> Task (Maybe B.Builder)
emit maybeBackend details sources whole cores request =
  case maybeBackend of
    Nothing -> Task.throw (Exit.GenerateNoBackend (Whole._programTarget whole))
    Just backend ->
      Just <$> _backendEmit backend details sources whole cores request

-- | A stage read back from files, and the check that it is this build's
-- (@m2-seam.md@ §DS5 item 4).
--
-- __The program file is checked, not obeyed.__ The driver has just built the
-- project, so it knows what the roots, target, mode and runtime are; what it
-- does not know is whether the directory it was pointed at came from a build
-- that agreed. A stage 3 run with @--optimize@ that resumes a stage 2 run
-- without it is the mistake a staged harness target will make, and an equality
-- on four small fields is what turns it from a silently wrong program into a
-- message. The Core itself is taken from the files: that is the seam.
--
-- __A resumed build reports one link twice.__ 'Cores' carries the front end's
-- Core and the passes', and a process resumed at 'Stage.Passed' was handed only
-- the second; @GENG_DUMP_LINK@'s @== before the passes@ section is then the
-- emitted link as well. That is true rather than convenient — the stage did not
-- run the passes and has nothing to report from before them.
resumed :: Target.Target -> Details.Details -> Build.Artifacts -> Request -> FilePath -> Task (Whole.Program, Map.Map ModuleName.Canonical Core.Module)
resumed target details artifacts request dir =
  Task.io $
    do
      (whole, modules) <- Stage.read dir
      let asked = wholeProgram target details artifacts request modules
      if whole == asked
        then return (whole, modules)
        else
          error $
            "GENG_STAGE_READ: "
              ++ dir
              ++ " holds a program this build is not:\n  the files say "
              ++ show whole
              ++ "\n  this build is "
              ++ show asked

-- | What the build is, besides its modules (D378): the roots in the order the
-- build names them, the target, whether it is @--optimize@d, and the runtime
-- the project declares.
--
-- The runtime comes off the outline's platform, which is the build system's
-- vocabulary; 'Whole.Runtime' is Core's, and this is the one place the two
-- meet.
wholeProgram :: Target.Target -> Details.Details -> Build.Artifacts -> Request -> Map.Map ModuleName.Canonical Core.Module -> Whole.Program
wholeProgram target details artifacts request cores =
  Whole.Program
    { Whole._programRoots =
        [Whole.Root home name | Core.QualName home name <- coreRoots target (runtimeOf details) artifacts cores],
      Whole._programTarget = target,
      Whole._programMode =
        case _requestMode request of
          Dev -> Whole.Dev
          Prod -> Whole.Prod,
      Whole._programRuntime = runtimeOf details
    }

runtimeOf :: Details.Details -> Whole.Runtime
runtimeOf (Details.Details _ validOutline _ _ _ _) =
  case platform of
    Platform.Common -> Whole.Common
    Platform.Browser -> Whole.Browser
    Platform.Node -> Whole.Node
    Platform.Host -> Whole.Host
  where
    platform =
      case validOutline of
        Details.ValidApp p _ -> p
        Details.ValidPkg p _ _ _ -> p

-- | The roots a backend links from, as Core names.
wholeRoots :: Whole.Program -> [Core.QualName]
wholeRoots whole =
  [Core.QualName home name | Whole.Root home name <- Whole._programRoots whole]

-- JAVASCRIPT

-- | The linked Core program, emitted by "Generate.CoreJS" and wrapped as the
-- request's 'Shape' says.
--
-- There is one JavaScript emitter. Until §J18 there were two, and this chose
-- between them on @GENG_JS_NATIVE@ — the switch that let the corpus run every
-- case through each, which is what made the Core path a measured claim rather
-- than a stated one (@docs\/m1a-js-on-core.md@ §J3 items 6 and 7). It stopped
-- being useful when the old path stopped being an independent answer.
--
-- An @--optimize@ build fills in the field table and skips the C spike.
javaScript :: Backend
javaScript =
  Backend $ \details sources whole cores (Request mode shape maybeSources) ->
    do
      let target = Whole._programTarget whole
      kernels <- kernelChunks details
      dumpLink whole kernels cores
      program <- linkCore whole kernels (_coresPassed cores)
      exts <- externFiles target sources program
      let jsMode =
            case mode of
              Dev -> Mode.Dev
              Prod -> Mode.Prod (CoreJS.shortenFieldNames (CoreJS.fieldNames program))
          CoreJS.GeneratedResult source sourceMap = CoreJS.generate jsMode program kernels exts
          mapped leadingLines js =
            case maybeSources of
              Nothing -> js
              Just moduleSources -> SourceMap.generateOnto leadingLines moduleSources sourceMap js
      return $
        case shape of
          Bare -> mapped 0 source
          NodeScript name -> mapped Node.leadingLines (Node.sandwich name source)
          BrowserScript name -> mapped Html.scriptLeadingLines (Html.script name source)
          HtmlPage name -> Html.sandwich name (mapped Html.leadingLines source)

-- TARGET

-- | The build's target against the modules it is made of, before any backend is
-- asked (@ffi.md@ F1, D77, D320), and then whether there is a backend.
--
-- The modules are the project's own and every module they refer to, a module
-- at a time ('Target.reached'), so a module is refused for an extern nothing
-- in the program calls, as F1 says a build that imports it is. That is what
-- leaves 'externFiles' only a missing file to find: an extern with no @js@ row
-- and no body can no longer reach it.
checkTarget :: Target.Target -> Details.Details -> Build.Artifacts -> Task (Maybe Backend)
checkTarget target details artifacts@(Build.Artifacts pkg _ _ _) =
  let own = Map.mapKeys (ModuleName.Canonical pkg) (ownCore artifacts)
   in checkReached target (Map.union own (Details.loadCores details)) (Map.keys own)

checkReached :: Target.Target -> Map.Map ModuleName.Canonical Core.Module -> [ModuleName.Canonical] -> Task (Maybe Backend)
checkReached target cores starts =
  case Target.refusals target (Target.reached cores starts) of
    [] -> return (backendFor target)
    refusals -> Task.throw (Exit.GenerateTargetRefused target refusals)

-- PROGRAM CORE

-- | Every module of the program, in Core (M1a).
--
-- The backend is handed a program rather than a module at a time, so Core has to
-- arrive the same way the objects do: the dependencies' from 'Details', the
-- project's own from the 'Build.Artifacts'. This is the plumbing the JS backend
-- will read; nothing generates code from it yet.
--
-- __Every module contributes, cached or not__ (D98). A 'Build.Cached' module
-- used to contribute nothing, because @.greni@ held an interface and no Core;
-- the day the artifact cache came back was going to be the day that became a
-- silently smaller program. It has a @.grenc@ beside it now, in C10's wire
-- format, and "Build" reads it before it will call a module cached at all. The
-- dependencies' side is the same change: 'Details.loadCores' was an
-- @IO (MVar (Maybe _))@ with a @fromMaybe Map.empty@ standing here, and is a
-- total function over a 'Details' that already holds them.
programCore :: Details.Details -> Build.Artifacts -> IO (Map.Map ModuleName.Canonical Core.Module)
programCore details artifacts@(Build.Artifacts pkg _ _ _) =
  do
    let deps = Details.loadCores details
    let own = Map.mapKeys (ModuleName.Canonical pkg) (ownCore artifacts)
    throughWire (Map.union own deps)

-- | Every module out through the wire format and back, when @GENG_WIRE=1@ asks
-- (D90) — and written to @GENG_DUMP_WIRE@ when that asks.
--
-- This is where the serializer becomes load-bearing rather than merely present.
-- It sits in 'programCore' rather than beside the backend so that one switch
-- covers a build, a @--optimize@ build and a @GENG_DUMP_PROGRAM_CORE@ dump.
--
-- Failure is fatal and is not an @Exit.Generate@: a module that will not encode
-- or will not decode is a defect in the compiler, not a problem with the user's
-- program — except for D91's out-of-range integer literal, which is the one
-- thing a user can write that this refuses, and which says so.
throughWire :: Map.Map ModuleName.Canonical Core.Module -> IO (Map.Map ModuleName.Canonical Core.Module)
throughWire =
  roundTrip Dump.wireDir

-- | "Core.Pass" over the program, and the wire again after it (X19).
--
-- Every backend reads what this returns, so it is where the post-pass Core is
-- written when @GENG_DUMP_PASSED@ asks, and where @GENG_WIRE=1@ puts it through
-- the bytes a second time. Before this the passes ran after the only round
-- trip, so the Core a backend reads — join points, jumps, decision trees,
-- specialized copies — had never been encoded by any gate, and C11's Geng port
-- of the passes had nothing byte-level to be held to.
passed :: Whole.Program -> Map.Map ModuleName.Canonical Core.Module -> IO (Map.Map ModuleName.Canonical Core.Module)
passed whole named =
  do
    -- the alias names lowering gave records are the refinement checker's,
    -- which has read them by now; the passes see records (TO31)
    let cores = Map.map Erase.aliases named
        roots = [Core.QualName home name | Whole.Root home name <- Whole._programRoots whole]
        (after, notes) = Pass.runAccounted (Whole._programTarget whole) roots cores
    case Dump.inlineReport of
      Nothing -> return ()
      Just file -> writeFile file (concatMap inlineNote notes)
    case Dump.passedDir of
      Nothing -> return ()
      Just dir ->
        mapM_
          (\(home, core) -> Dump.writeModule dir home (Pretty.moduleToBuilder (Dump.options home) core))
          (Map.toAscList after)
    roundTrip Dump.passedDir after

-- | One line of @GENG_INLINE_REPORT@ (D1005): the call's module, its row and
-- column, the function called, and why the pass left it a call.
inlineNote :: Inline.Note -> String
inlineNote (Inline.Note home row col (Core.QualName callHome name) why) =
  List.intercalate "\t" [ModuleName.toChars (ModuleName._module home), show row, show col, ModuleName.toChars (ModuleName._module callHome) ++ "." ++ N.toChars name, why] ++ "\n"

-- | Encode every module, write the bytes to @dir@ if there is one, and decode
-- them back if @GENG_WIRE=1@ asks.
roundTrip :: Maybe FilePath -> Map.Map ModuleName.Canonical Core.Module -> IO (Map.Map ModuleName.Canonical Core.Module)
roundTrip wireDir cores
  | not Dump.wireRoundTrip && Maybe.isNothing wireDir = return cores
  | otherwise = Map.traverseWithKey oneModule cores
  where
    oneModule home core =
      case Wire.encode core of
        Left problems ->
          error (unlines (("Core.Wire: " ++ ModuleName.toChars (ModuleName._module home)) : problems))
        Right encoded ->
          do
            case wireDir of
              Nothing -> return ()
              Just dir -> Dump.writeWire dir home (B.byteString encoded)
            if not Dump.wireRoundTrip
              then return core
              else case Wire.decode encoded of
                Right back -> return back
                Left err ->
                  error
                    ( "Core.Wire: what "
                        ++ ModuleName.toChars (ModuleName._module home)
                        ++ " encoded to does not decode: "
                        ++ Wire.renderError err
                    )

-- | The Core of the modules being built, by raw name.
--
-- 'programCore' is this plus the dependencies', keyed canonically. It is
-- separate because 'checkForDebugUses' wants exactly this half — @--optimize@
-- rejects a @Debug@ use in the project and not in a package it depends on — and
-- wants the raw name, which is what the error prints.
--
-- A cached module contributes its Core like any other, which matters twice
-- over here: 'checkForDebugUses' is @--optimize@'s check, and a cached
-- module whose @Debug@ use went unreported would be a rejection that depended
-- on whether the file happened to be in the cache.
ownCore :: Build.Artifacts -> Map.Map ModuleName.Raw Core.Module
ownCore (Build.Artifacts _ _ roots modules) =
  Map.fromList (map moduleCore modules ++ Maybe.mapMaybe rootCore (NE.toList roots))
  where
    moduleCore modul =
      case modul of
        Build.Fresh name _ core -> (name, core)
        Build.Cached name _ core -> (name, core)

    rootCore root =
      case root of
        Build.Inside _ -> Nothing
        Build.Outside name _ core -> Just (name, core)

-- | What the kernel JavaScript refers to, read off the chunks the builder
-- already holds (C16, @docs\/m1a-js-on-core.md@ §J7's two caveats).
--
-- "Core.Program" needs it for two reasons and neither is optional. Kernel
-- JavaScript calls back into Gren, so a linker that does not know those edges
-- drops code the kernel calls; and it names record fields, which @--optimize@
-- has to shorten together with the ones Gren code names. The chunks stay here —
-- C16's whole point is that they never enter the IR — and only the names cross.
--
-- The graph's own field census is not the answer to the second half: it is the
-- whole program's, kernel and Gren at once, where the linker wants each kernel
-- module's share attributed to it so that an unreached one contributes nothing.
kernelBackend :: Map.Map N.Name [K.Chunk] -> Map.Map ModuleName.Canonical Core.Module -> Program.Backend
kernelBackend kernels _ =
  Program.Backend
    { Program._backendKernels = Map.map kernelInfo kernels,
      Program._backendEdges = Map.empty
    }

kernelInfo :: [K.Chunk] -> Program.Kernel
kernelInfo chunks =
  Program.Kernel
    { Program._kernelGren = Set.fromList [Core.QualName home name | K.GrenVar home name <- chunks],
      Program._kernelKernels = Set.fromList [short | K.JsVar short _ <- chunks],
      Program._kernelFields = Map.keysSet (K.countFields chunks)
    }

-- A runtime's entry points used to be edges from here into kernel modules: a
-- @main@ to @Scheduler@ and @Platform@, and a @Task@ extern to @Scheduler@.
-- Since step 8b the scheduler and the export are helpers the backend emits
-- itself, ahead of every binding (D285, @m1b-source.md@ §SO24), so no
-- declaration needs an edge. The REPL's to @Debug@ was the last, and D410
-- deleted the REPL.

-- | The linked Core program (§J15).
--
-- This is the whole of what the emitter is handed besides the kernel chunks: one
-- call to `Core.Program.link`, with the roots 'coreRoots' names and the kernel
-- information 'kernelInfo' reads off those same chunks.
linkCore :: Whole.Program -> Map.Map N.Name [K.Chunk] -> Map.Map ModuleName.Canonical Core.Module -> Task Program.Program
linkCore whole kernels passedCores =
  Task.io $
    do
      let language = Target.language (Whole._programTarget whole)
      let cores = Program.chooseExterns language Dump.externBodies passedCores
      let program = Program.link (kernelBackend kernels cores) cores (wholeRoots whole)
      reported program
      return (checked program)

-- | @GENG_SPECIALIZE_REPORT@: the same question 'checked' asks, written down
-- instead of refused.
reported :: Program.Program -> IO ()
reported program =
  case Dump.specializeReport of
    Nothing -> return ()
    Just file ->
      writeFile file (unlines (List.sort (map Program.qualToChars (Program.unspecialized program))))

-- | @GENG_SPECIALIZE_STRICT=1@: the linked program carries no witness node.
--
-- D127 puts the question to a linked program rather than to a module, and this
-- is the only place it can be asked: 'Core.Pass.run' has every module but not
-- the roots, so it cannot tell a binding nothing reaches from one the pass
-- failed to reach. Off by default, because §G27.3 makes giving up on a site
-- legitimate — the witness path still runs. On for @harness/run.py@\'s
-- @geng-hs-spec@ target, where it is the standing form of the measurement that
-- the pass is complete on every program the corpus has.
--
-- @GENG_MONO_STRICT=1@ is the same question for types (D491): no reachable
-- binding has a type variable left in it once "Core.Pass.Mono" has run.
checked :: Program.Program -> Program.Program
checked program =
  strictly Dump.monoStrict "GENG_MONO_STRICT" "still have a type variable" (Program.polymorphic program) $
    strictly Dump.specializeStrict "GENG_SPECIALIZE_STRICT" "still carry a witness or type-abstraction node" (Program.unspecialized program) $
      program
  where
    strictly on flag what names result
      | not on || null names = result
      | otherwise =
          error $
            flag
              ++ ": "
              ++ show (length names)
              ++ " reachable binding(s) "
              ++ what
              ++ ":\n"
              ++ unlines (map (("  " ++) . Program.qualToChars) names)

-- | The kernel modules' JavaScript, which C16 keeps in the build system.
--
-- 'Gren.Details' parses it and holds it; both consumers here read it from there.
-- 'kernelInfo' takes the /names/ out of a module's chunks for the linker and
-- 'Generate.CoreJS' splices the chunks themselves — two readings of one thing,
-- and neither of them is a reading of a graph. They were, until §J13: a chunk
-- travelled inside an @Opt.Kernel@ node because the graph was the only thing
-- that reached the backend.
kernelChunks :: Details.Details -> Task (Map.Map N.Name [K.Chunk])
kernelChunks details =
  return (Details.loadKernels details)

-- | The program's roots, as Core names.
--
-- A root module's @main@, when it has one. That question used to be put to the
-- old pipeline — @gatherMains@ read the @Opt.Main@ that @Optimize.Module@
-- attached — and C19 records the same fact in Core beside the binding, so it is
-- put to Core here. There were two classifications of @main@ and now there is
-- one: 'Core.Lower.Module.mainOf' was @Optimize.Module.addDefHelp@'s case for
-- case, agreeing by inspection, and `Nitpick.Main` reads the surviving one.
--
-- The order is by module name, which is what @gatherMains@' @Map.keys@ gave
-- and what C6 wants; the order the roots were named on the command line is not
-- a property of the program.
--
-- The kernel modules a runtime enters through are /not/ here. They were, and it
-- was wrong: a root makes a kernel module reachable and says nothing about when
-- it is emitted, so a port's @var@ could still land above the chunk it
-- registers itself in. They were edges instead, and are now helpers the backend
-- emits ahead of everything (§SO24).
--
-- __On the @beam@ target a root module's exposed values are roots too__
-- (D399, @m2-interop.md@ §EI13). A BEAM program is a set of modules another
-- Erlang program loads and calls, so what a module exposes is what an Erlang
-- caller may name, and a build of modules none of which has a @main@ is a
-- library: the backend writes the modules and no entry point. The order is the
-- same, module by module and then by name, with @main@ among the exposed
-- names wherever it sorts. JavaScript keeps @main@ alone, since
-- @MakeNonMainFilesIntoJavaScript@ already refuses a JavaScript build of
-- modules with no @main@.
--
-- __And so is every module OTP calls into__ (D414, @m2-interop.md@ §EI21). A
-- @Beam.Server@ callback module or a module exposing a @Beam.Worker@ is named
-- by an Erlang child specification, which the build cannot read, and a build
-- that left one off the command line succeeded and then died at start with
-- @undefined function app\@Grid\@Scheduler:init/0@. So each of the project's
-- own modules the build compiled that 'callbackModule' says is one is rooted as
-- a named module is. Only the project's own: 'cores' holds every module of
-- every dependency, reached or not, and a dependency's callback module is not
-- one this covers.
coreRoots :: Target.Target -> Whole.Runtime -> Build.Artifacts -> Map.Map ModuleName.Canonical Core.Module -> [Core.QualName]
coreRoots target runtime (Build.Artifacts pkg _ roots _) cores =
  [ Core.QualName home name
  | home <- Set.toAscList (Set.fromList (named ++ called)),
    Just modul <- [Map.lookup home cores],
    name <- rootsOf modul
  ]
  where
    named = map (ModuleName.Canonical pkg . rootName) (NE.toList roots)
    called =
      case target of
        Target.Beam ->
          [ home
          | (home@(ModuleName.Canonical owner _), modul) <- Map.toList cores,
            owner == pkg,
            callbackModule modul
          ]
        _ -> []
    rootsOf modul =
      Set.toAscList . Set.fromList $
        [N._main | Maybe.isJust (Core._moduleMain modul)]
          ++ case (target, runtime) of
            (Target.Beam, _) -> [name | Core.QualName _ name <- Core._moduleExports modul]
            (_, Whole.Host) -> [name | Core.QualName _ name <- Core._moduleExports modul]
            _ -> []
    rootName root =
      case root of
        Build.Inside name -> name
        Build.Outside name _ _ -> name

-- | Is this a module OTP calls into (D414)? Its exposed @init@ answers
-- @Beam.Server.Init@, or one of its exposed values answers
-- @Beam.Worker.Worker@: the two types of the @beam@ package's that only an
-- Erlang child specification can start. Known to the compiler by name, as
-- @Task@ is.
--
-- __Or it exposes an application's supervision tree__ (D436,
-- @m2-otp-app.md@ §OA10): a value of @Beam.Supervisor.Supervisor@, which
-- the application's start module calls by name, as the manifest's
-- @supervisor@ says, and which nothing in the build imports.
callbackModule :: Core.Module -> Bool
callbackModule modul =
  any
    callback
    [ (Core._binderName binder, Core._binderType binder)
    | binder <- map Core._bindBinder (Core._moduleDefs modul),
      Core.QualName (Core._moduleName modul) (Core._binderName binder) `elem` Core._moduleExports modul
    ]
  where
    callback (name, tipe) =
      case answer tipe of
        Core.TCon (Core.QualName (ModuleName.Canonical owner home) typeName) _
          | owner == Pkg.beam ->
              (is home "Beam.Server" && is typeName "Init" && is name "init")
                || (is home "Beam.Worker" && is typeName "Worker")
                || (is home "Beam.Supervisor" && is typeName "Supervisor")
        _ -> False
    is name chars =
      N.toChars name == chars
    answer tipe =
      case tipe of
        Core.TForall _ _ body -> answer body
        Core.TFun _ result -> answer result
        _ -> tipe

-- | Every root has one name to be exported under, or the build is refused
-- (D400, @m2-interop.md@ §EI13).
--
-- A constrained root has none. R1 specializes a constrained binding at each
-- type the program uses it at, into copies named by the instance each is
-- (@sumAll$s@ and eight hex digits, D456), and what is left under the binding's own name
-- takes a witness record as its first argument, which nothing outside Geng
-- can build. So a root that carries a constraint is refused by name, and the
-- report says to expose a wrapper at one type. Only 'coreRoots''s @beam@ roots
-- can be constrained: a @main@ is a @Task Never {}@ (C19).
--
-- It is asked of the front end's Core, which is the Core the declared types
-- are in. A build resumed from a stage was checked by the process that wrote
-- the stage, and 'resumed' holds the roots it read to the roots it would have.
--
-- __A library's exports are asked more__ (geng-lang @m3-embed.md@ D619, D620),
-- since each is to be one C function with one signature: no type variable,
-- constrained or not, and nothing that needs a scheduler ('crossesToC').
checkRoots :: Whole.Program -> Map.Map ModuleName.Canonical Core.Module -> Task ()
checkRoots whole cores =
  case Whole._programRuntime whole of
    Whole.Host ->
      case [problem | Core.QualName home name <- wholeRoots whole, Just problem <- [crossesToC home name]] of
        [] -> return ()
        problems -> Task.throw (Exit.GenerateExportsDoNotCross problems)
    _ ->
      case [problem | Core.QualName home name <- wholeRoots whole, Just problem <- [constrained home name]] of
        [] -> return ()
        problems -> Task.throw (Exit.GenerateConstrainedRoots problems)
  where
    rootBinder home name =
      do
        modul <- Map.lookup home cores
        List.find ((== name) . Core._binderName) $
          map Core._bindBinder (Core._moduleDefs modul)
            ++ map Core._externBinder (Core._moduleExterns modul)
    rootType home name =
      Core._binderType <$> rootBinder home name
    crossesToC home name =
      do
        binder <- rootBinder home name
        case exportProblems (Core._binderType binder) ++ refinedArguments home binder ++ refinedRecords (Core._binderType binder) of
          [] -> Nothing
          problems -> Just (ModuleName._module home, name, problems)
    -- A predicate on a value the host gives, which nothing checks at the
    -- boundary (geng-lang review-2026-11-21 N3): an argument's, or a
    -- callback's answer, each arrow it is under turning who gives it. D869
    -- refuses one on an extern's signature, the boundary the other way.
    refinedArguments home binder =
      case Map.lookup home cores of
        Nothing -> []
        Just modul ->
          [ Exit.ExportRefined (lastIsResult (Core._namedPath named)) (Core._binderName (Core._namedBinder named)) (Utf8.toChars (Core._namedSource named))
          | sig <- Core._moduleSignatures modul,
            Core._sigBinder sig == binder,
            named <- Core._sigNamed sig,
            Maybe.isJust (Core._namedPredicate named),
            odd (length [() | Core.StepArg _ <- Core._namedPath named])
          ]
    -- A record the host gives whose alias is refined (TO17): the host holds
    -- a handle to such a record only from an export, and one answering the
    -- same record unrefined is a handle of the same type.
    refinedRecords tipe =
      List.nub [Exit.ExportRefinedRecord (Core._qnName alias) | alias <- givenRecords False tipe, Set.member alias refinedAliases]
    givenRecords hostGives t =
      case t of
        Core.TFun args result -> concatMap (givenRecords (not hostGives)) args ++ givenRecords hostGives result
        Core.TRecord fields _ -> [alias | hostGives, Just alias <- [Core.recordAlias t]] ++ concatMap (givenRecords hostGives . snd) fields
        Core.TCon _ args -> concatMap (givenRecords hostGives) args
        Core.TForall _ _ body -> givenRecords hostGives body
        _ -> []
    refinedAliases =
      Set.fromList
        [ Core._aliasName alias
        | modul <- Map.elems cores,
          alias <- Core._moduleAliases modul,
          Maybe.isJust (Core._aliasInvariant alias) || not (null (Core._aliasElements alias))
        ]
    lastIsResult path =
      case reverse [step | step <- path, isPositional step] of
        Core.StepResult : _ -> True
        _ -> False
    isPositional step =
      case step of
        Core.StepArg _ -> True
        Core.StepResult -> True
        _ -> False
    constrained home name =
      do
        tipe <- rootType home name
        case tipe of
          Core.TForall _ constraints@(_ : _) _ ->
            Just
              ( ModuleName._module home,
                name,
                List.nub [className | Core.CClass (Core.QualName _ className) _ <- constraints]
              )
          _ -> Nothing

-- | Why an export of a library cannot be one C function, in the order the
-- type mentions each, or nothing when it can (geng-lang @m3-embed.md@ D619,
-- D620, @ffi.md@ F2).
--
-- __A type variable__, constrained or not, an open record's row among them:
-- F2 gives every type one C shape, and a variable is none, so an export is
-- monomorphic. A constrained one is named with its classes, as the @beam@
-- refusal names them. __A @Task@__, a @Source@ or a @Process.Id@ anywhere in
-- the type, an argument's or a field's as much as the answer: a library runs
-- no scheduler (D15, D620), so each of the three is a value nothing in it can
-- use. Everything else crosses, a scalar by value and the rest as a handle.
--
-- It is the type as written that is asked. What a custom type holds is the
-- generator's question, since the header exposes it through accessors it
-- writes (@m3-embed.md@ §EM13 step 3).
exportProblems :: Core.Type -> [Exit.ExportProblem]
exportProblems tipe =
  filter (not . shadowed) found
  where
    found = List.nub (go tipe)
    -- A constrained variable is named once, with its classes.
    shadowed problem =
      case problem of
        Exit.ExportVariable name -> any (isConstrained name) found
        _ -> False
    isConstrained name problem =
      case problem of
        Exit.ExportConstrained v _ -> v == name
        _ -> False
    go t =
      case t of
        Core.TVar name -> [Exit.ExportVariable name]
        Core.TCon qual args -> [Exit.ExportRuntimeType (runtimeType qual) | isRuntimeType qual] ++ concatMap go args
        Core.TFun args result -> concatMap go args ++ go result
        Core.TRecord fields row -> concatMap (go . snd) fields ++ [Exit.ExportVariable r | Just r <- [row]]
        Core.TForall names constraints body ->
          [ Exit.ExportConstrained name [className | Core.CClass (Core.QualName _ className) (Core.TVar v) <- constraints, v == name]
          | name <- names,
            any (\(Core.CClass _ c) -> c == Core.TVar name) constraints
          ]
            ++ go body
    isRuntimeType qual =
      Maybe.isJust (lookup qual runtimeTypes)
    runtimeType qual =
      Maybe.fromMaybe "" (lookup qual runtimeTypes)
    runtimeTypes =
      [ (Core.QualName ModuleName.taskInternal (N.fromChars "Task"), "Task"),
        (Core.QualName ModuleName.source (N.fromChars "Source"), "Source"),
        (Core.QualName ModuleName.process (N.fromChars "Id"), "Process.Id")
      ]

-- | @GENG_DUMP_PROGRAM_CORE@: the program's Core, module by module, with the
-- same file names as "Compile"'s per-module dump so that the two are comparable
-- as directories.
--
-- The front end's Core, before the passes, which is what the directory has
-- always held; @GENG_DUMP_PASSED@ is the other one (D343). It is a stage of the
-- build rather than a backend's business, so it is written here.
dumpProgramCore :: Map.Map ModuleName.Canonical Core.Module -> Task ()
dumpProgramCore modules =
  case Dump.programDir of
    Nothing -> return ()
    Just dir ->
      Task.io $
        mapM_
          (\(home, core) -> Dump.writeModule dir home (Pretty.moduleToBuilder (Dump.options home) core))
          (Map.toAscList modules)

-- | @GENG_DUMP_LINK@ and @GENG_DUMP_PRIMS@: 'Core.Program.link''s summary —
-- what the roots reach, in what order, and what they refer to that Core cannot
-- supply yet — and the primitive table that link reads.
--
-- __Both reports describe two links__ (D380): the front end's, and the one the
-- build emits, in that order, under the markers @== before the passes@ and
-- @== as emitted@. They differ on 122 of the corpus's 131 cases, which is what
-- made reporting only the first a measurement of the wrong program: on 16 of
-- them the passes empty a @missing@ list that §X5 reads as the C kernel's
-- budget, and specialization moves @bindings@ by as much as 35. Two sections in
-- one file rather than two files, so a reviewer sees what the passes did to a
-- program in the diff itself.
--
-- The emitted half is the one 'Core.Prim' coverage is asked of (D337, and the
-- prims report's second section), since a primitive no backend is handed is
-- one nothing has to implement.
--
-- @GENG_LINK_ROOTS=exports@ links every export instead of the program's roots,
-- which is a measurement rather than a mode ('Dump.linkEveryExport').
dumpLink :: Whole.Program -> Map.Map N.Name [K.Chunk] -> Cores -> Task ()
dumpLink whole kernels cores =
  case (Dump.linkFile, Dump.primsFile) of
    (Nothing, Nothing) -> return ()
    (maybeFile, maybePrims) ->
      Task.io $
        do
          let language = Target.language (Whole._programTarget whole)
              linked modules =
                let chosen = Program.chooseExterns language Dump.externBodies modules
                    roots =
                      if Dump.linkEveryExport
                        then concatMap Core._moduleExports (Map.elems chosen)
                        else wholeRoots whole
                 in Program.link (kernelBackend kernels chosen) chosen roots
              before = linked (_coresFront cores)
              emitted = linked (_coresPassed cores)
              report render =
                B.stringUtf8 "== before the passes\n"
                  <> render before
                  <> B.stringUtf8 "\n== as emitted\n"
                  <> render emitted
          case maybeFile of
            Nothing -> return ()
            Just file -> B.writeFile file (report Program.render)
          case maybePrims of
            Nothing -> return ()
            Just file -> B.writeFile file (report Program.renderPrims)

-- EXTERN FILES

-- | Every source the build was handed, by package: the project's own and each
-- dependency's, as "Make" holds them.
--
-- A @js@ extern's implementation is @src/Ext/<Module>.js@ (F1, D198), and the
-- front end reads it with the package's other sources under the name
-- @Ext.<Module>@, as it reads kernel JavaScript under @Gren.Kernel.<Module>@.
-- So it is already inside every dependency's fingerprint, and a changed
-- implementation file is a changed package without a second mechanism.
type ExtSources =
  Map.Map Pkg.Name (Map.Map ModuleName.Raw BS.ByteString)

-- | 'ExtSources' from what "Make" is handed. The project's own
-- package is named the way "Build" names it, a dummy name for an application.
extSources :: Outline.Outline -> Build.Sources -> Map.Map Pkg.Name Details.Dependency -> ExtSources
extSources outline sources deps =
  let own =
        case outline of
          Outline.App _ -> Pkg.application
          Outline.Pkg pkgOutline -> Outline._pkg_name pkgOutline
   in Map.insert own (Map.map Build._source_data sources) (Map.map Details._dep_sources deps)

-- | The implementation file of every reachable @js@ extern, by package and
-- module (D198).
--
-- A reachable extern whose file is not there is refused here, at build time,
-- rather than left for the program to find when it loads. One with no @js@ row
-- at all never gets here: 'checkTarget' has refused its module.
-- A file that is there but lacks the function, or has it at another arity, is
-- the load-time check F1's table gives JavaScript.
--
-- The rows are the target's language ('Target.language'), but the file is
-- still JavaScript's, since @js@ is the only target 'checkReached' lets
-- through; it moves behind the JavaScript backend with the rest (@m2-seam.md@
-- §DS5).
externFiles :: Target.Target -> ExtSources -> Program.Program -> Task (Map.Map (Pkg.Name, N.Name) BS.ByteString)
externFiles target sources program =
  let wanted =
        [ ( home,
            Core._binderName (Core._externBinder e),
            [modul | Core.ExternImpl language (modul : _) <- Core._externImpls e, language == Target.language target]
          )
        | (home, e) <- Program._progExterns program
        ]
      found =
        [ case moduls of
            [] -> error ("Generate.externFiles: " ++ N.toChars name ++ " has no js row, which checkTarget refuses")
            modul : _ ->
              let pkg = ModuleName._package home
                  short = N.fromChars (Utf8.toChars modul)
               in case Map.lookup (N.fromChars ("Ext." ++ Utf8.toChars modul)) =<< Map.lookup pkg sources of
                    Nothing -> Left (ModuleName._module home, name, "src/Ext/" ++ Utf8.toChars modul ++ ".js")
                    Just bytes -> Right ((pkg, short), bytes)
        | (home, name, moduls) <- wanted
        ]
   in case [problem | Left problem <- found] of
        [] -> return (Map.fromList [file | Right file <- found])
        problems -> Task.throw (Exit.GenerateExternUnimplemented problems)

-- CHECK FOR DEBUG

-- | @--optimize@ rejects a program that still calls @Debug@ (@Nitpick.Debug@).
--
-- Asked of Core rather than of the old pipeline's graph, because the answer is
-- in Core: canonicalization turns every reference to a value in the @Debug@
-- module into @Can.VarDebug@, and "Core.Lower.Expression" lowers that to an
-- @EGlobal@ whose home is 'ModuleName.debug'. One walk over the module's
-- bindings finds them.
checkForDebugUses :: Build.Artifacts -> Task ()
checkForDebugUses artifacts =
  case Map.keys (Map.filter Nitpick.hasDebugUses (ownCore artifacts)) of
    [] -> return ()
    m : ms -> Task.throw (Exit.GenerateCannotOptimizeDebugValues m ms)
