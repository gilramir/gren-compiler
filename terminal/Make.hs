module Make
  ( Flags (..),
    Output (..),
    run,
  )
where

import Build qualified
import Control.Monad (when)
import Core.AST qualified as Core
import Core.Target qualified as Target
import Data.ByteString.Builder qualified as B
import Data.ByteString.Char8 qualified as ByteString8
import Data.Map (Map)
import Data.Map qualified as Map
import Data.Maybe qualified as Maybe
import Data.NonEmptyList qualified as NE
import File qualified
import Generate qualified
import Gren.Details qualified as Details
import Gren.ModuleName qualified as ModuleName
import Gren.Outline (Outline)
import Gren.Outline qualified as Outline
import Gren.Package qualified as Package
import Gren.Platform qualified as Platform
import Reporting qualified
import Reporting.Exit qualified as Exit
import Reporting.Task qualified as Task
import System.Directory qualified as Dir
import System.FilePath qualified as FP
import System.Environment qualified as Env
import System.IO qualified as IO

-- FLAGS

data Flags = Flags
  { _optimize :: Bool,
    _sourceMaps :: Bool,
    _output :: Maybe Output,
    _report :: Bool,
    _paths :: [ModuleName.Raw],
    _project_path :: String,
    _outline :: Outline,
    _root_sources :: Build.Sources,
    _dependencies :: Map Package.Name Details.Dependency,
    _simulate :: Bool
  }
  deriving (Show)

data Output
  = Exe FilePath
  | JS FilePath
  | Html FilePath
  | DevNull
  | DevStdOut
  deriving (Show)

-- RUN

type Task a = Task.Task Exit.Make a

run :: Flags -> IO ()
run flags@(Flags optimize _ maybeOutput report _ _ _ _ _ _) =
  do
    style <- getStyle optimize maybeOutput report
    -- TODO: File locking in frontend
    Reporting.attemptWithStyle style Exit.makeToReport $
      runHelp style flags

runHelp :: Reporting.Style -> Flags -> IO (Either Exit.Make ())
runHelp style flags@(Flags optimize withSourceMaps maybeOutput _ modules root outline sources deps simulate) =
  Task.run $
    do
      desiredMode <- getMode optimize
      details <- Task.eio Exit.MakeBadDetails (Details.load root outline deps)
      let platform = getPlatform details
      case modules of
        [] ->
          do
            exposed <- getExposed details
            cores <- buildExposed style root details sources exposed
            -- A package's own goals are checked as a program's are (D859):
            -- 'False' is the build stopped for the checker.
            goesOn <- Task.mapError Exit.MakeBadGenerate (Generate.packageCut "" details cores)
            when goesOn (Task.io (Reporting.releaseHeld style))
        p : ps ->
          do
            artifacts <- buildPaths style root details sources (reachOf outline) (NE.List p ps)
            -- 'False' is a build stopped for the refinement checker, its
            -- Core written for the CLI (D833): nothing to write out.
            goesOn <- Task.mapError Exit.MakeBadGenerate (Generate.refinementCut details artifacts)
            -- An optimized build's "Success!" waits for its Debug check,
            -- which printed it before refusing DEBUG REMNANTS (geng-lang
            -- gren-open-issues.md §GI16). Generate checks again, cheaply.
            when (goesOn && optimize) $
              Task.mapError Exit.MakeBadGenerate (Generate.checkForDebugUses details artifacts)
            when goesOn (Task.io (Reporting.releaseHeld style))
            let mains = getMains artifacts
                -- 'Nothing' is a build that stopped after a stage and wrote
                -- its Core (@GENG_STAGE_WRITE@, Core.Stage): there is no
                -- bundle, and so there is nothing to write out.
                generate shape =
                  Task.mapError Exit.MakeBadGenerate $
                    Generate.make (targetOf outline) details (Generate.extSources outline sources deps) artifacts $
                      Generate.Request desiredMode shape (if withSourceMaps then Just (gatherSources flags) else Nothing) simulate
                build shape path names =
                  do
                    result <- generate shape
                    case result of
                      Nothing -> return ()
                      Just bundle -> writeToDisk style path bundle names
            case maybeOutput of
              _ | not goesOn -> return ()
              _ | Target.Beam <- targetOf outline -> beamBuild artifacts mains maybeOutput (generate Generate.Bare)
              _ | Platform.Host <- platform -> hostBuild artifacts maybeOutput (generate Generate.Bare)
              Nothing ->
                case (platform, mains) of
                  (_, []) ->
                    return ()
                  (Platform.Browser, [name]) ->
                    build (Generate.HtmlPage name) "index.html" (NE.List name [])
                  (Platform.Node, [name]) ->
                    build (Generate.NodeScript name) "app" (NE.List name [])
                  (_, name : names) ->
                    build Generate.Bare "index.js" (NE.List name names)
              Just DevStdOut ->
                case getMains artifacts of
                  [] ->
                    return ()
                  _ ->
                    do
                      result <- generate Generate.Bare
                      case result of
                        Nothing -> return ()
                        Just bundle -> Task.io $ B.hPutBuilder IO.stdout bundle
              Just DevNull ->
                return ()
              Just (Exe target) ->
                case platform of
                  Platform.Node -> do
                    name <- hasOneMain artifacts
                    build (Generate.NodeScript name) target (NE.List name [])
                  _ -> do
                    Task.throw Exit.MakeExeOnlyForNodePlatform
              Just (JS target) ->
                case getNoMains artifacts of
                  [] | Platform.Browser <- platform, [name] <- mains ->
                    build (Generate.BrowserScript name) target (NE.List name [])
                  [] ->
                    build Generate.Bare target (Build.getRootNames artifacts)
                  name : names ->
                    Task.throw (Exit.MakeNonMainFilesIntoJavaScript name names)
              Just (Html target) ->
                case platform of
                  Platform.Browser -> do
                    name <- hasOneMain artifacts
                    build (Generate.HtmlPage name) target (NE.List name [])
                  _ -> do
                    Task.throw Exit.MakeHtmlOnlyForBrowserPlatform

-- | A build for the @beam@ target, which is never written here: 'generate'
-- stops at the passed Core (@GENG_STAGE_WRITE@) and the front end runs the BEAM
-- backend over it (D382). So all that is decided here is whether there is a
-- program to stage.
--
-- __A build with no @main@ is a library__ (D399, @m2-interop.md@ §EI13). Its
-- roots are the named modules' exposed values ('Generate.coreRoots'), and the
-- backend writes their modules with no @geng_main@ and no escript. So no
-- @main@ is not an error here, and two are, since a BEAM program has one entry
-- point. A build that exposes nothing and has no @main@ would be an empty
-- directory, and is refused rather than written.
--
-- The shape is 'Generate.Bare' whatever the output: the shapes are JavaScript
-- wrappers, and nothing past the stage reads one.
beamBuild :: Build.Artifacts -> [ModuleName.Raw] -> Maybe Output -> Task (Maybe B.Builder) -> Task ()
beamBuild artifacts mains maybeOutput generate =
  case maybeOutput of
    Just DevNull -> return ()
    _ ->
      case mains of
        first : second : more -> Task.throw (Exit.MakeBeamManyMains first second more)
        _ ->
          case getNothingToCall artifacts of
            name : names
              | length (name : names) == length (NE.toList (Build.getRootNames artifacts)) ->
                  Task.throw (Exit.MakeBeamNothingToCall name names)
            _ -> () <$ generate

-- | A build for @runtime = "host"@, a library a C, Go or Python program loads
-- (geng-lang @m3-embed.md@ D619). Like 'beamBuild' it is never written here:
-- only the @native@ target reaches @host@, and a @native@ build stops at the
-- passed Core for the front end to finish.
--
-- __A library is one module__, and its exports are the values that module
-- exposes ('Generate.coreRoots'), each held to what can cross to C by
-- 'Generate.checkRoots'. Two modules would be two sets of names in one
-- header with nothing to say which a value came from, and a module that
-- exposes no value would be a library with nothing to call. A @main@ is
-- refused before this, by "Nitpick.Main".
hostBuild :: Build.Artifacts -> Maybe Output -> Task (Maybe B.Builder) -> Task ()
hostBuild artifacts maybeOutput generate =
  case maybeOutput of
    Just DevNull -> return ()
    _ ->
      case NE.toList (Build.getRootNames artifacts) of
        first : second : more -> Task.throw (Exit.MakeHostManyModules first second more)
        _ ->
          case getNothingToCall artifacts of
            name : _ -> Task.throw (Exit.MakeHostNothingToExport name)
            [] -> () <$ generate

-- | The root modules that have neither a @main@ nor an exposed value, which a
-- @beam@ build has no root in.
getNothingToCall :: Build.Artifacts -> [ModuleName.Raw]
getNothingToCall (Build.Artifacts _ _ roots modules) =
  [ name
  | root <- NE.toList roots,
    let name = rootName root,
    Just core <- [rootCore modules root],
    null (Core._moduleExports core),
    Maybe.isNothing (Core._moduleMain core)
  ]
  where
    rootName root =
      case root of
        Build.Inside name -> name
        Build.Outside name _ _ -> name

rootCore :: [Build.Module] -> Build.Root -> Maybe Core.Module
rootCore modules root =
  case root of
    Build.Outside _ _ core -> Just core
    Build.Inside name ->
      Maybe.listToMaybe
        [ core
        | modul <- modules,
          (found, core) <- [moduleCore modul],
          found == name
        ]
  where
    moduleCore modul =
      case modul of
        Build.Fresh found _ core -> (found, core)
        Build.Cached found _ core -> (found, core)

-- GET INFORMATION

getStyle :: Bool -> Maybe Output -> Bool -> IO Reporting.Style
getStyle optimize maybeOutput report =
  case (maybeOutput, report) of
    -- JSON first: it is silent on success too, so the program on standard
    -- output stays clean, and a failure is still reported as asked.
    (_, True) -> return Reporting.json
    (Just DevStdOut, _) -> return Reporting.silent
    (_, False) ->
      do
        -- The run the refinement checker may stop holds its "Success!"
        -- (D844): the CLI prints the refusal, or the run after it the build.
        -- An optimized build holds it too, until its Debug check passes.
        stage <- Env.lookupEnv "GENG_REFINE_STAGE"
        if optimize || maybe False (/= "") stage then Reporting.heldTerminal else Reporting.terminal

getMode :: Bool -> Task Generate.Mode
getMode optimize =
  return (if optimize then Generate.Prod else Generate.Dev)

getExposed :: Details.Details -> Task (NE.List ModuleName.Raw)
getExposed (Details.Details _ validOutline _ _ _ _ _) =
  case validOutline of
    Details.ValidApp _ _ ->
      Task.throw Exit.MakeAppNeedsFileNames
    Details.ValidPkg _ _ exposed _ ->
      case exposed of
        [] -> Task.throw Exit.MakePkgNeedsExposing
        m : ms -> return (NE.List m ms)

getPlatform :: Details.Details -> Platform.Platform
getPlatform (Details.Details _ validOutline _ _ _ _ _) = do
  case validOutline of
    Details.ValidApp platform _ ->
      platform
    Details.ValidPkg platform _ _ _ ->
      platform

-- BUILD PROJECTS

buildExposed :: Reporting.Style -> FilePath -> Details.Details -> Build.Sources -> NE.List ModuleName.Raw -> Task [Core.Module]
buildExposed style root details sources exposed =
  Task.eio Exit.MakeCannotBuild $
    Build.fromExposed style root details sources Build.KeepCore exposed

buildPaths :: Reporting.Style -> FilePath -> Details.Details -> Build.Sources -> Build.Reach -> NE.List ModuleName.Raw -> Task Build.Artifacts
buildPaths style root details sources reach modules =
  Task.eio Exit.MakeCannotBuild $
    Build.fromMainModules style root details sources reach modules

-- | How much of the project this build compiles (D426, @m2-interop.md@ §EI25).
--
-- A @beam@ build compiles all of it, because a module OTP enters is named by an
-- Erlang child specification rather than by an import, and 'Generate.coreRoots'
-- can only root a callback module the build compiled. Every other target
-- compiles what its roots reach.
reachOf :: Outline -> Build.Reach
reachOf outline =
  case targetOf outline of
    Target.Beam -> Build.WholeProject
    _ -> Build.FromRoots

-- GET MAINS

getMains :: Build.Artifacts -> [ModuleName.Raw]
getMains (Build.Artifacts _ _ roots modules) =
  Maybe.mapMaybe (getMain modules) (NE.toList roots)

-- | Does this root module declare a @main@?
--
-- Asked of Core (C19), which is where the answer is: @Core._moduleMain@ is the
-- classification `Core.Lower.Module.mainOf` made, and it is the same one
-- `Generate.coreRoots` links from. It used to be asked of the old pipeline's
-- @Opt.LocalGraph@, whose @main@ field held the same fact.
getMain :: [Build.Module] -> Build.Root -> Maybe ModuleName.Raw
getMain modules root =
  case root of
    Build.Inside name ->
      if any (isMain name) modules
        then Just name
        else Nothing
    Build.Outside name _ core ->
      if Maybe.isJust (Core._moduleMain core)
        then Just name
        else Nothing

-- | __Both constructors ask Core__, and until the cache worked only one of them
-- could.
--
-- A 'Build.Cached' module used to answer from a 'Bool' the builder had put in
-- @d.dat@, set by a syntactic scan for a top-level value named @main@. That is
-- not the same question 'Core._moduleMain' answers: C19 records @main@ as a
-- declaration only when its /type/ makes it one, so a module with a @main@ that
-- is an ordinary value would have been a program when it came from the cache
-- and not one when it was freshly compiled. Nothing could hit it while the
-- cache was unreachable. Carrying Core in the constructor makes the two cases
-- one question again, and 'Gren.Details.Local' no longer stores the flag.
isMain :: ModuleName.Raw -> Build.Module -> Bool
isMain targetName modul =
  case modul of
    Build.Fresh name _ core ->
      Maybe.isJust (Core._moduleMain core) && name == targetName
    Build.Cached name _ core ->
      Maybe.isJust (Core._moduleMain core) && name == targetName

-- HAS ONE MAIN

hasOneMain :: Build.Artifacts -> Task ModuleName.Raw
hasOneMain (Build.Artifacts _ _ roots modules) =
  case roots of
    NE.List root [] -> Task.mio Exit.MakeNoMain (return $ getMain modules root)
    NE.List _ (_ : _) -> Task.throw Exit.MakeMultipleFiles

-- GET MAINLESS

getNoMains :: Build.Artifacts -> [ModuleName.Raw]
getNoMains (Build.Artifacts _ _ roots modules) =
  Maybe.mapMaybe (getNoMain modules) (NE.toList roots)

getNoMain :: [Build.Module] -> Build.Root -> Maybe ModuleName.Raw
getNoMain modules root =
  case root of
    Build.Inside name ->
      if any (isMain name) modules
        then Nothing
        else Just name
    Build.Outside name _ core ->
      if Maybe.isJust (Core._moduleMain core)
        then Nothing
        else Just name

-- WRITE TO DISK

gatherSources :: Flags -> Map ModuleName.Canonical String
gatherSources (Flags _ _ _ _ _ _ outline sources deps _) =
  let mappedSources =
        case outline of
          Outline.App _ ->
            Map.map Build._source_data (Map.mapKeys (ModuleName.Canonical Package.application) sources)
          Outline.Pkg pkgOutline ->
            Map.map Build._source_data (Map.mapKeys (ModuleName.Canonical (Outline._pkg_name pkgOutline)) sources)

      mappedModules =
        Map.foldrWithKey
          ( \packageName depSources acc ->
              Map.union
                (Map.mapKeys (ModuleName.Canonical packageName) (Details._dep_sources depSources))
                acc
          )
          mappedSources
          deps
   in Map.map ByteString8.unpack mappedModules

writeToDisk :: Reporting.Style -> FilePath -> B.Builder -> NE.List ModuleName.Raw -> Task ()
writeToDisk style target builder names =
  Task.io $
    do
      Dir.createDirectoryIfMissing True (FP.takeDirectory target)
      File.writeBuilder target builder
      Reporting.reportGenerate style names target

-- GENERATE

-- | What the build is for: an application's @target@, which is @js@ unless its
-- @geng.toml@ says otherwise. A package is built for nothing in particular, and
-- only an application is ever generated.
targetOf :: Outline -> Target.Target
targetOf outline =
  case outline of
    Outline.App app -> Outline._app_target app
    Outline.Pkg _ -> Target.Js
