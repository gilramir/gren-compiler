{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE OverloadedStrings #-}
{-# OPTIONS_GHC -Wno-unused-do-bind #-}

module Build
  ( fromExposed,
    fromPaths,
    fromMainModules,
    Reach (..),
    Artifacts (..),
    Root (..),
    Module (..),
    CachedInterface (..),
    DocsGoal (..),
    getRootNames,
    Source (..),
    Sources,
  )
where

import AST.Canonical qualified as Can
import AST.Source qualified as Src
import AbsoluteSrcDir (AbsoluteSrcDir (..))
import AbsoluteSrcDir qualified
import Compile qualified
import Control.Concurrent (forkIO)
import Control.Concurrent.MVar
import Control.Monad (filterM)
import Control.Monad qualified as Monad
import Core.AST qualified as Core
import Core.Wire qualified as Wire
import Data.Binary qualified as Binary
import Data.ByteString qualified as B
import Data.ByteString.Lazy qualified as BL
import Data.ByteString.Internal (ByteString)
import Data.Char qualified as Char
import Data.Graph qualified as Graph
import Data.List qualified as List
import Data.Map (Map)
import Data.Map.Strict ((!))
import Data.Map.Strict qualified as Map
import Data.Map.Utils qualified as Map
import Data.Maybe qualified as Maybe
import Data.Name qualified as Name
import Data.NonEmptyList qualified as NE
import Data.OneOrMore qualified as OneOrMore
import Data.Set qualified as Set
import Directories qualified as Dirs
import File qualified
import Gren.Details qualified as Details
import Gren.Docs qualified as Docs
import Gren.Fingerprint qualified as FP
import Gren.Interface qualified as I
import Gren.ModuleName qualified as ModuleName
import Gren.Outline qualified as Outline
import Gren.Package qualified as Pkg
import Gren.Platform qualified as P
import Json.Encode qualified as E
import Parse.Module qualified as Parse
import Reporting qualified
import Reporting.Annotation qualified as A
import Reporting.Error qualified as Error
import Reporting.Error.Docs qualified as EDocs
import Reporting.Error.Import qualified as Import
import Reporting.Error.Syntax qualified as Syntax
import Reporting.Exit qualified as Exit
import System.Directory qualified as Dir
import System.FilePath ((<.>))
import System.FilePath qualified as FP

-- ENVIRONMENT

data Env = Env
  { _key :: Reporting.BKey,
    _root :: FilePath,
    _project :: Parse.ProjectType,
    _platform :: P.Platform,
    _srcDirs :: [AbsoluteSrcDir],
    _buildID :: Details.BuildID,
    _locals :: Map.Map ModuleName.Raw Details.Local,
    _foreigns :: Map.Map ModuleName.Raw Details.Foreign
  }

makeEnv :: Reporting.BKey -> FilePath -> Details.Details -> IO Env
makeEnv key root (Details.Details _ validOutline buildID locals foreigns _ _) =
  case validOutline of
    Details.ValidApp platform givenSrcDirs ->
      do
        srcDirs <- traverse (Outline.toAbsoluteSrcDir root) (NE.toList givenSrcDirs)
        return $ Env key root Parse.Application platform srcDirs buildID locals foreigns
    Details.ValidPkg platform pkg _ _ ->
      do
        srcDir <- Outline.toAbsoluteSrcDir root (Outline.RelativeSrcDir "src")
        return $ Env key root (Parse.Package pkg) platform [srcDir] buildID locals foreigns

-- FORK

-- PERF try using IORef semephore on file crawl phase?
-- described in Chapter 13 of Parallel and Concurrent Programming in Haskell by Simon Marlow
-- https://www.oreilly.com/library/view/parallel-and-concurrent/9781449335939/ch13.html#sec_conc-par-overhead
--
fork :: IO a -> IO (MVar a)
fork work =
  do
    mvar <- newEmptyMVar
    _ <- forkIO $ putMVar mvar =<< work
    return mvar

forkWithKey :: (k -> a -> IO b) -> Map.Map k a -> IO (Map.Map k (MVar b))
forkWithKey func dict =
  Map.traverseWithKey (\k v -> fork (func k v)) dict

-- FROM EXPOSED

data Source = Source
  { _source_path :: FilePath,
    _source_data :: ByteString
  }
  deriving (Show)

type Sources = Map ModuleName.Raw Source

fromExposed :: Reporting.Style -> FilePath -> Details.Details -> Sources -> DocsGoal docs -> NE.List ModuleName.Raw -> IO (Either Exit.BuildProblem docs)
fromExposed style root details sources docsGoal exposed@(NE.List e es) =
  Reporting.trackBuild style $ \key ->
    do
      env <- makeEnv key root details

      -- crawl
      mvar <- newEmptyMVar
      let docsNeed = toDocsNeed docsGoal
      roots <- Map.fromKeysA (fork . crawlModule env mvar sources docsNeed) (e : es)
      putMVar mvar roots
      mapM_ readMVar roots
      statuses <- traverse readMVar =<< readMVar mvar

      -- compile
      case checkMidpoint (Details.loadInterfaces details) statuses of
        Left problem ->
          return (Left (Exit.BuildProjectProblem problem))
        Right foreigns ->
          do
            rmvar <- newEmptyMVar
            resultMVars <- forkWithKey (checkModule env foreigns rmvar) statuses
            putMVar rmvar resultMVars
            results <- traverse readMVar resultMVars
            writeDetails root details results
            finalized <- finalizeExposed root (docsTargets details results) docsGoal exposed results
            return (finalized >>= checkDeclaredTarget details results)

-- | A package built as the project is held to its declared @target@ the way it
-- is when it is built as a dependency ("Gren.Details", D321), once its modules
-- have compiled.
checkDeclaredTarget :: Details.Details -> Map.Map ModuleName.Raw Result -> docs -> Either Exit.BuildProblem docs
checkDeclaredTarget (Details.Details _ validOutline _ _ _ _ _) results docs =
  case validOutline of
    Details.ValidPkg _ pkg _ declared ->
      case Details.targetDrift pkg declared (Map.mapMaybe resultCore results) of
        Just drift -> Left (Exit.BuildProjectProblem (Exit.BP_TargetDrift drift))
        Nothing -> Right docs
    Details.ValidApp _ _ ->
      Right docs
  where
    resultCore result =
      case result of
        RNew _ _ core _ -> Just core
        RSame _ _ core _ -> Just core
        RCached _ _ core -> Just core
        _ -> Nothing

-- | Each module's targets added to the documentation (geng-lang
-- @geng-doc.md@ §DC13, Dgmk47), from this package's Core and its
-- dependencies'. An application has no documentation to add them to.
docsTargets :: Details.Details -> Map.Map ModuleName.Raw Result -> Docs.Documentation -> Docs.Documentation
docsTargets details@(Details.Details _ validOutline _ _ _ _ _) results =
  case validOutline of
    Details.ValidPkg _ pkg _ _ ->
      let own = Map.mapKeys (ModuleName.Canonical pkg) (Map.mapMaybe toCore results)
       in Docs.withTargets pkg (Map.union own (Details.loadCores details))
    Details.ValidApp _ _ ->
      id

-- FROM PATHS

data Artifacts = Artifacts
  { _name :: Pkg.Name,
    _deps :: Dependencies,
    _roots :: NE.List Root,
    _modules :: [Module]
  }

-- | A module of the project being built.
--
-- __Both constructors carry the module's Core__, on its way to 'Generate': M1a
-- re-targets the JS backend onto Core, and the backend is handed a whole
-- program rather than a module at a time. 'Cached' carries it because a cached
-- module now has a @.grenc@ beside its @.greni@ — C10's wire format, read back
-- by "Core.Wire" (D98). It did not, and this constructor did not have the
-- field, for as long as the cache was unreachable and the format did not
-- exist; a 'Cached' module contributing nothing was a silently smaller
-- program waiting to happen.
--
-- The interface is still an 'MVar', because a cached module's interface is
-- needed only if something that is being recompiled imports it, and the Core is
-- not, because everything that is linked needs it.
data Module
  = Fresh ModuleName.Raw I.Interface Core.Module
  | Cached ModuleName.Raw (MVar CachedInterface) Core.Module

type Dependencies =
  Map.Map ModuleName.Canonical I.DependencyInterface

fromPaths :: Reporting.Style -> FilePath -> Details.Details -> Sources -> NE.List FilePath -> IO (Either Exit.BuildProblem Artifacts)
fromPaths style root details sources paths =
  Reporting.trackBuild style $ \key ->
    do
      env <- makeEnv key root details

      elroots <- findRoots env paths
      case elroots of
        Left problem ->
          return (Left (Exit.BuildProjectProblem problem))
        Right lroots ->
          do
            -- crawl
            smvar <- newMVar Map.empty
            srootMVars <- traverse (fork . crawlRoot env smvar sources) lroots
            sroots <- traverse readMVar srootMVars
            statuses <- traverse readMVar =<< readMVar smvar

            case checkMidpointAndRoots (Details.loadInterfaces details) statuses sroots of
              Left problem ->
                return (Left (Exit.BuildProjectProblem problem))
              Right foreigns ->
                do
                  -- compile
                  rmvar <- newEmptyMVar
                  resultsMVars <- forkWithKey (checkModule env foreigns rmvar) statuses
                  putMVar rmvar resultsMVars
                  rrootMVars <- traverse (fork . checkRoot) sroots
                  results <- traverse readMVar resultsMVars
                  writeDetails root details results
                  toArtifacts env foreigns results <$> traverse readMVar rrootMVars

-- | How much of the project a build compiles (D426, @m2-interop.md@ §EI25).
--
-- 'FromRoots' is what a build has always done: the modules the named roots
-- reach through their imports, and nothing else.
--
-- 'WholeProject' compiles every module the project has, whether anything
-- imports it or not. The @beam@ target asks for it, because on the BEAM a
-- module can be entered without any Geng naming it: an OTP child specification
-- names a callback module as an atom, which is not an import, and D414 roots
-- such a module only if the build compiled it. The grid port found what that
-- costs — six of its seven servers were not compiled, and the tree died at
-- start (§EI24.2). The price is that a module the program does not use is
-- compiled, so its errors are the build's; on a target where nothing outside
-- Geng can enter a module, that price buys nothing, which is why this is not
-- what every build does.
data Reach
  = FromRoots
  | WholeProject
  deriving (Show)

-- | The project's own Geng modules, which are what 'WholeProject' compiles.
--
-- 'Sources' holds more than those: the frontend puts every kernel and extern
-- implementation file in it too, keyed by the module it belongs to
-- (@src\/Ext\/Terms.js@ as @Ext.Terms@), because 'Generate.extSources' reads
-- them from here. Handing one to the crawler would have it parsed as Geng.
gengModules :: Sources -> [ModuleName.Raw]
gengModules sources =
  [name | (name, Source path _) <- Map.toList sources, List.isSuffixOf ".geng" path]

fromMainModules :: Reporting.Style -> FilePath -> Details.Details -> Sources -> Reach -> NE.List ModuleName.Raw -> IO (Either Exit.BuildProblem Artifacts)
fromMainModules style root details sources reach rootModules =
  Reporting.trackBuild style $ \key ->
    do
      env <- makeEnv key root details

      -- crawl
      smvar <- newMVar Map.empty
      srootMVars <- traverse (fork . crawlRootModule env smvar sources) rootModules
      sroots <- traverse readMVar srootMVars
      _ <-
        case reach of
          FromRoots -> return ()
          WholeProject -> crawlDeps env smvar sources (gengModules sources) ()
      statuses <- traverse readMVar =<< readMVar smvar

      case checkMidpointAndRoots (Details.loadInterfaces details) statuses sroots of
        Left problem ->
          return (Left (Exit.BuildProjectProblem problem))
        Right foreigns ->
          do
            -- compile
            rmvar <- newEmptyMVar
            resultsMVars <- forkWithKey (checkModule env foreigns rmvar) statuses
            putMVar rmvar resultsMVars
            rrootMVars <- traverse (fork . checkRoot) sroots
            results <- traverse readMVar resultsMVars
            writeDetails root details results
            toArtifacts env foreigns results <$> traverse readMVar rrootMVars

-- GET ROOT NAMES

getRootNames :: Artifacts -> NE.List ModuleName.Raw
getRootNames (Artifacts _ _ roots _) =
  fmap getRootName roots

getRootName :: Root -> ModuleName.Raw
getRootName root =
  case root of
    Inside name -> name
    Outside name _ _ -> name

-- CRAWL

type StatusDict =
  Map.Map ModuleName.Raw (MVar Status)

data Status
  = SCached Details.Local
  | SChanged Details.Local B.ByteString Src.Module DocsNeed
  | SBadImport Import.Problem
  | SBadSyntax FilePath B.ByteString Syntax.Error
  | SForeign Pkg.Name
  | SKernel

crawlDeps :: Env -> MVar StatusDict -> Sources -> [ModuleName.Raw] -> a -> IO a
crawlDeps env mvar sources deps blockedValue =
  do
    statusDict <- takeMVar mvar
    let depsDict = Map.fromKeys (\_ -> ()) deps
    let newsDict = Map.difference depsDict statusDict
    statuses <- Map.traverseWithKey crawlNew newsDict
    putMVar mvar (Map.union statuses statusDict)
    mapM_ readMVar statuses
    return blockedValue
  where
    crawlNew name () = fork (crawlModule env mvar sources noDocs name)

crawlRootModuleHelp :: Env -> MVar StatusDict -> Sources -> DocsNeed -> ModuleName.Raw -> IO Status
crawlRootModuleHelp env mvar sources docsNeed name =
  case Map.lookup name sources of
    Just source ->
      if Name.isKernel name
        then return $ SBadImport Import.NotFound
        else crawlKnown env mvar sources docsNeed name source
    Nothing ->
      return $ SBadImport Import.NotFound

crawlModule :: Env -> MVar StatusDict -> Sources -> DocsNeed -> ModuleName.Raw -> IO Status
crawlModule env@(Env _ _ projectType _ _ _ _ foreigns) mvar sources docsNeed name =
  case Map.lookup name sources of
    Just source ->
      -- Core's module of the name gives way to this one, unless it is a
      -- default import (Dnene137).
      case maybe [] (\(Details.Foreign dep deps) -> Details.givesWay name (dep : deps)) (Map.lookup name foreigns) of
        dep : deps ->
          return $ SBadImport $ Import.Ambiguous (_source_path source) [] dep deps
        [] ->
          if Name.isKernel name
            then
              if Parse.isKernel projectType
                then return SKernel
                else return $ SBadImport Import.NotFound
            else crawlKnown env mvar sources docsNeed name source
    Nothing ->
      case Map.lookup name foreigns of
        Just (Details.Foreign dep deps) ->
          -- Another dependency's module takes the name from core's, as the
          -- project's own does above; core's is it when it is the only one.
          case Details.givesWay name (dep : deps) of
            [] ->
              return $ SForeign dep
            [one] ->
              return $ SForeign one
            d1 : d2 : ds ->
              return $ SBadImport $ Import.AmbiguousForeign d1 d2 ds
        Nothing ->
          return $ SBadImport Import.NotFound

-- | A module the last build knew about, if the bytes are still the same ones
-- (D96).
--
-- __The fingerprint is the whole of the freshness test here__, and it is asked
-- of the source the frontend just handed us rather than of the file's
-- modification time. 'Details.Local' says why that is two different questions
-- and why the other one — an import's interface having moved since this module
-- was last compiled — is answered later, in 'checkDepsHelp', where the results
-- of this build are in scope.
--
-- __A module whose docs are wanted is never cached__, because the cache does
-- not hold any. `SCached` compiles with `DocsNeed False` when it compiles at
-- all and `toDocs` gives `Nothing` when it does not, so taking this path for an
-- exposed module means @geng package docs@ writes @{}@ and exits 0 — a silent wrong
-- answer, and the second run of it differs from the first. Only the exposed
-- roots ask for docs, so what this costs is recompiling those.
crawlKnown :: Env -> MVar StatusDict -> Sources -> DocsNeed -> ModuleName.Raw -> Source -> IO Status
crawlKnown env mvar sources docsNeed name source@(Source _ bytes) =
  case Map.lookup name (_locals env) of
    Just local
      | Details._source local == FP.ofBytes bytes && not (needsDocs docsNeed) ->
          do
            -- the interface on disk must be the one the last finished build
            -- recorded: a build that died after writing a new one left it
            -- there (review-2026-11-21 B1)
            onDisk <- File.readBytes (Dirs.greni (_root env) name)
            case (onDisk, Details._interface local) of
              (Just written, Just recorded)
                | FP.ofBytes written == recorded ->
                    crawlDeps env mvar sources (Details._deps local) (SCached local)
              _ ->
                crawlFile env mvar sources docsNeed name source
    _ ->
      crawlFile env mvar sources docsNeed name source

crawlFile :: Env -> MVar StatusDict -> Sources -> DocsNeed -> ModuleName.Raw -> Source -> IO Status
crawlFile env@(Env _ _ projectType _ _ buildID locals _) mvar sources docsNeed expectedName (Source path source) =
  case Parse.fromByteString projectType source of
    Left err ->
      return $ SBadSyntax path source err
    Right modul@(Src.Module maybeActualName _ _ imports _ _ _ _ _ _ _ _ _ _ _ _ _) ->
      case maybeActualName of
        Nothing ->
          return $ SBadSyntax path source (Syntax.ModuleNameUnspecified expectedName)
        Just name@(A.At _ actualName) ->
          if expectedName /= actualName
            then return $ SBadSyntax path source (Syntax.ModuleNameMismatch expectedName name)
            else
              if Name.isReservedModule actualName
                then return $ SBadSyntax path source (Syntax.ModuleNameReserved name)
                else
                  let deps = map (Src.getImportName . snd) imports
                      -- The interface has not been computed yet, so '_lastChange'
                      -- stays where it was and 'compile' moves it if the interface
                      -- comes out different. A module the cache has never seen
                      -- starts at this build.
                      previous = Map.lookup expectedName locals
                      lastChange = maybe buildID Details._lastChange previous
                      local = Details.Local path (FP.ofBytes source) deps lastChange buildID (previous >>= Details._interface) (previous >>= Details._core)
                   in crawlDeps env mvar sources deps (SChanged local source modul docsNeed)

-- CHECK MODULE

type ResultDict =
  Map.Map ModuleName.Raw (MVar Result)

data Result
  = -- | The 'Core.Module' field carries no bang, so a build that generates no
    -- code never forces the lowering.
    RNew !Details.Local !I.Interface Core.Module !(Maybe Docs.Module)
  | RSame !Details.Local !I.Interface Core.Module !(Maybe Docs.Module)
  | -- | Not compiled this time. The 'Details.Local' is last build's, which is
    -- what carries the '_lastChange' a dependent has to compare itself
    -- against, and the Core came off disk.
    RCached !Details.Local !(MVar CachedInterface) Core.Module
  | RNotFound Import.Problem
  | RProblem Error.Module
  | RBlocked
  | RForeign I.Interface
  | RKernel

data CachedInterface
  = Unneeded
  | Loaded I.Interface
  | Corrupted

checkModule :: Env -> Dependencies -> MVar ResultDict -> ModuleName.Raw -> Status -> IO Result
checkModule env@(Env _ root projectType _ _ _ _ _) foreigns resultsMVar name status =
  case status of
    SCached local@(Details.Local path _ deps _ lastCompile _ _) ->
      do
        results <- readMVar resultsMVar
        depsStatus <- checkDeps root results deps lastCompile
        case depsStatus of
          DepsChange ifaces ->
            do
              source <- File.readUtf8 path
              case Parse.fromByteString projectType source of
                Right modul -> compile env noDocs local source ifaces modul
                Left err ->
                  return $
                    RProblem $
                      Error.Module name path source (Error.BadSyntax err)
          DepsSame same cached ->
            do
              -- The last thing that can send a cached module back to the
              -- compiler, and the only one that is a property of the cache
              -- rather than of the sources: @.grenc@ has to be there and has to
              -- decode. A missing or corrupt one costs a recompile and nothing
              -- else, which is what makes tampering with @.geng/@ a non-event --
              -- and it is why this is read here rather than when the artifacts
              -- are assembled, where the answer would arrive too late to act on.
              --
              -- __Recompiling here has to load the imports' interfaces__, which
              -- is why @same@ and @cached@ are bound rather than discarded.
              -- 'DepsSame' means no import changed, not that this module has
              -- none.
              maybeCore <- readCore root name (Details._core local)
              case maybeCore of
                Just core ->
                  do
                    mvar <- newMVar Unneeded
                    return (RCached local mvar core)
                Nothing ->
                  do
                    source <- File.readUtf8 path
                    case Parse.fromByteString projectType source of
                      Left err ->
                        return $
                          RProblem $
                            Error.Module name path source (Error.BadSyntax err)
                      Right modul ->
                        do
                          maybeLoaded <- loadInterfaces root same cached
                          case maybeLoaded of
                            Nothing -> return RBlocked
                            Just ifaces -> compile env noDocs local source ifaces modul
          DepsBlock ->
            return RBlocked
          DepsNotFound problems ->
            do
              source <- File.readUtf8 path
              return $
                RProblem $
                  Error.Module name path source $
                    case Parse.fromByteString projectType source of
                      Right (Src.Module _ _ _ imports _ _ _ _ _ _ _ _ _ _ _ _ _) ->
                        Error.BadImports (toImportErrors env results imports problems)
                      Left err ->
                        Error.BadSyntax err
    SChanged local@(Details.Local path _ deps _ lastCompile _ _) source modul@(Src.Module _ _ _ imports _ _ _ _ _ _ _ _ _ _ _ _ _) docsNeed ->
      do
        results <- readMVar resultsMVar
        depsStatus <- checkDeps root results deps lastCompile
        case depsStatus of
          DepsChange ifaces ->
            compile env docsNeed local source ifaces modul
          DepsSame same cached ->
            do
              maybeLoaded <- loadInterfaces root same cached
              case maybeLoaded of
                Nothing -> return RBlocked
                Just ifaces -> compile env docsNeed local source ifaces modul
          DepsBlock ->
            return RBlocked
          DepsNotFound problems ->
            return $
              RProblem $
                Error.Module name path source $
                  Error.BadImports (toImportErrors env results imports problems)
    SBadImport importProblem ->
      return (RNotFound importProblem)
    SBadSyntax path source err ->
      return $
        RProblem $
          Error.Module name path source $
            Error.BadSyntax err
    SForeign home ->
      case foreigns ! ModuleName.Canonical home name of
        I.Public iface -> return (RForeign iface)
        I.Private _ _ _ -> error $ "mistakenly seeing private interface for " ++ Pkg.toChars home ++ " " ++ ModuleName.toChars name
    SKernel ->
      return RKernel

-- CHECK DEPS

data DepsStatus
  = DepsChange (Map.Map ModuleName.Raw I.Interface)
  | DepsSame [Dep] [CDep]
  | DepsBlock
  | DepsNotFound (NE.List (ModuleName.Raw, Import.Problem))

checkDeps :: FilePath -> ResultDict -> [ModuleName.Raw] -> Details.BuildID -> IO DepsStatus
checkDeps root results deps lastCompile =
  checkDepsHelp root results deps [] [] [] [] False 0 lastCompile

type Dep = (ModuleName.Raw, I.Interface)

type CDep = (ModuleName.Raw, MVar CachedInterface)

-- | @lastDepChange@ is the newest 'Details._lastChange' among the imports and
-- @lastCompile@ is when this module was last compiled. A module whose imports
-- all came back unchanged /in this build/ can still be stale, if one of them
-- changed in a build this one was not part of — that is the second of the two
-- reasons 'Details.Local' documents, and this pair of numbers is the whole of
-- it.
checkDepsHelp :: FilePath -> ResultDict -> [ModuleName.Raw] -> [Dep] -> [Dep] -> [CDep] -> [(ModuleName.Raw, Import.Problem)] -> Bool -> Details.BuildID -> Details.BuildID -> IO DepsStatus
checkDepsHelp root results deps new same cached importProblems isBlocked lastDepChange lastCompile =
  case deps of
    dep : otherDeps ->
      do
        result <- readMVar (results ! dep)
        case result of
          RNew local iface _ _ ->
            checkDepsHelp root results otherDeps ((dep, iface) : new) same cached importProblems isBlocked (max (Details._lastChange local) lastDepChange) lastCompile
          RSame local iface _ _ ->
            checkDepsHelp root results otherDeps new ((dep, iface) : same) cached importProblems isBlocked (max (Details._lastChange local) lastDepChange) lastCompile
          RCached local mvar _ ->
            checkDepsHelp root results otherDeps new same ((dep, mvar) : cached) importProblems isBlocked (max (Details._lastChange local) lastDepChange) lastCompile
          RNotFound prob ->
            checkDepsHelp root results otherDeps new same cached ((dep, prob) : importProblems) True lastDepChange lastCompile
          RProblem _ ->
            checkDepsHelp root results otherDeps new same cached importProblems True lastDepChange lastCompile
          RBlocked ->
            checkDepsHelp root results otherDeps new same cached importProblems True lastDepChange lastCompile
          RForeign iface ->
            checkDepsHelp root results otherDeps new ((dep, iface) : same) cached importProblems isBlocked lastDepChange lastCompile
          RKernel ->
            checkDepsHelp root results otherDeps new same cached importProblems isBlocked lastDepChange lastCompile
    [] ->
      case reverse importProblems of
        p : ps ->
          return $ DepsNotFound (NE.List p ps)
        [] ->
          if isBlocked
            then return DepsBlock
            else
              if null new && lastDepChange <= lastCompile
                then return $ DepsSame same cached
                else do
                  maybeLoaded <- loadInterfaces root same cached
                  case maybeLoaded of
                    Nothing -> return DepsBlock
                    Just ifaces -> return $ DepsChange $ Map.union (Map.fromList new) ifaces

-- TO IMPORT ERROR

toImportErrors :: Env -> ResultDict -> [([Src.Comment], Src.Import)] -> NE.List (ModuleName.Raw, Import.Problem) -> NE.List Import.Error
toImportErrors (Env _ _ _ _ _ _ locals foreigns) results imports problems =
  let knownModules =
        Set.unions
          [ Map.keysSet foreigns,
            Map.keysSet locals,
            Map.keysSet results
          ]

      unimportedModules =
        Set.difference knownModules (Set.fromList (map (Src.getImportName . snd) imports))

      regionDict =
        Map.fromList (map (\(_, Src.Import (A.At region name) _ _ _ _) -> (name, region)) imports)

      toError (name, problem) =
        Import.Error (regionDict ! name) name unimportedModules problem
   in fmap toError problems

-- LOAD CACHED INTERFACES

loadInterfaces :: FilePath -> [Dep] -> [CDep] -> IO (Maybe (Map.Map ModuleName.Raw I.Interface))
loadInterfaces root same cached =
  do
    loading <- traverse (fork . loadInterface root) cached
    maybeLoaded <- traverse readMVar loading
    case sequence maybeLoaded of
      Nothing ->
        return Nothing
      Just loaded ->
        return $ Just $ Map.union (Map.fromList loaded) (Map.fromList same)

loadInterface :: FilePath -> CDep -> IO (Maybe Dep)
loadInterface root (name, ciMvar) =
  do
    cachedInterface <- takeMVar ciMvar
    case cachedInterface of
      Corrupted ->
        do
          putMVar ciMvar cachedInterface
          return Nothing
      Loaded iface ->
        do
          putMVar ciMvar cachedInterface
          return (Just (name, iface))
      Unneeded ->
        do
          maybeIface <- File.readBinary (Dirs.greni root name)
          case maybeIface of
            Nothing ->
              do
                putMVar ciMvar Corrupted
                return Nothing
            Just iface ->
              do
                putMVar ciMvar (Loaded iface)
                return (Just (name, iface))

-- CHECK PROJECT

-- | The dependencies' interfaces arrive as a value rather than as an
-- @MVar (Maybe _)@ now: 'Gren.Details.load' has already read or built them and
-- fell back to building when it could not read them, so there is no longer a
-- point in the build at which they might not be there.
-- @Exit.BP_CannotLoadDependencies@ went with that.
checkMidpoint :: Dependencies -> Map.Map ModuleName.Raw Status -> Either Exit.BuildProjectProblem Dependencies
checkMidpoint foreigns statuses =
  case checkForCycles statuses of
    Nothing -> Right foreigns
    Just (NE.List name names) -> Left (Exit.BP_Cycle name names)

checkMidpointAndRoots :: Dependencies -> Map.Map ModuleName.Raw Status -> NE.List RootStatus -> Either Exit.BuildProjectProblem Dependencies
checkMidpointAndRoots foreigns statuses sroots =
  case checkForCycles statuses of
    Nothing ->
      case checkUniqueRoots statuses sroots of
        Nothing -> Right foreigns
        Just problem -> Left problem
    Just (NE.List name names) ->
      Left (Exit.BP_Cycle name names)

-- CHECK FOR CYCLES

checkForCycles :: Map.Map ModuleName.Raw Status -> Maybe (NE.List ModuleName.Raw)
checkForCycles modules =
  let !graph = Map.foldrWithKey addToGraph [] modules
      !sccs = Graph.stronglyConnComp graph
   in checkForCyclesHelp sccs

checkForCyclesHelp :: [Graph.SCC ModuleName.Raw] -> Maybe (NE.List ModuleName.Raw)
checkForCyclesHelp sccs =
  case sccs of
    [] ->
      Nothing
    scc : otherSccs ->
      case scc of
        Graph.AcyclicSCC _ -> checkForCyclesHelp otherSccs
        Graph.CyclicSCC [] -> checkForCyclesHelp otherSccs
        Graph.CyclicSCC (m : ms) -> Just (NE.List m ms)

type Node =
  (ModuleName.Raw, ModuleName.Raw, [ModuleName.Raw])

addToGraph :: ModuleName.Raw -> Status -> [Node] -> [Node]
addToGraph name status graph =
  let dependencies =
        case status of
          SCached local -> Details._deps local
          SChanged local _ _ _ -> Details._deps local
          SBadImport _ -> []
          SBadSyntax _ _ _ -> []
          SForeign _ -> []
          SKernel -> []
   in (name, name, dependencies) : graph

-- CHECK UNIQUE ROOTS

checkUniqueRoots :: Map.Map ModuleName.Raw Status -> NE.List RootStatus -> Maybe Exit.BuildProjectProblem
checkUniqueRoots insides sroots =
  let outsidesDict =
        Map.fromListWith OneOrMore.more (Maybe.mapMaybe rootStatusToNamePathPair (NE.toList sroots))
   in case Map.traverseWithKey checkOutside outsidesDict of
        Left problem ->
          Just problem
        Right outsides ->
          case sequence_ (Map.intersectionWithKey checkInside outsides insides) of
            Right () -> Nothing
            Left problem -> Just problem

rootStatusToNamePathPair :: RootStatus -> Maybe (ModuleName.Raw, OneOrMore.OneOrMore FilePath)
rootStatusToNamePathPair sroot =
  case sroot of
    SInside _ -> Nothing

checkOutside :: ModuleName.Raw -> OneOrMore.OneOrMore FilePath -> Either Exit.BuildProjectProblem FilePath
checkOutside name paths =
  case OneOrMore.destruct NE.List paths of
    NE.List p [] -> Right p
    NE.List p1 (p2 : _) -> Left (Exit.BP_RootNameDuplicate name p1 p2)

checkInside :: ModuleName.Raw -> FilePath -> Status -> Either Exit.BuildProjectProblem ()
checkInside name p1 status =
  case status of
    SCached local -> Left (Exit.BP_RootNameDuplicate name p1 (Details._path local))
    SChanged local _ _ _ -> Left (Exit.BP_RootNameDuplicate name p1 (Details._path local))
    SBadImport _ -> Right ()
    SBadSyntax _ _ _ -> Right ()
    SForeign _ -> Right ()
    SKernel -> Right ()

-- COMPILE MODULE

compile :: Env -> DocsNeed -> Details.Local -> B.ByteString -> Map.Map ModuleName.Raw I.Interface -> Src.Module -> IO Result
compile (Env key root projectType platform _ buildID _ _) docsNeed (Details.Local path fingerprint deps lastChange _ recorded _) source ifaces modul =
  let pkg = projectTypeToPkg projectType
   in case Compile.compile platform (isApplication projectType) pkg ifaces modul of
        Right (Compile.Artifacts canonical annotations _nodeTypes core) ->
          case makeDocs docsNeed canonical of
            Left err ->
              return $
                RProblem $
                  Error.Module (Src.getName modul) path source (Error.BadDocs err)
            Right docs ->
              do
                let name = Src.getName modul
                let iface = I.fromModule pkg ifaces canonical annotations
                let greni = Dirs.greni root name
                coreFingerprint <- writeCore root name core
                -- The interface is the same only if it is the one the last
                -- finished build recorded, not whatever `.greni` is on disk:
                -- a build that died after writing a new one left it there, and
                -- comparing against it left this module's importers compiled
                -- against the old one (review-2026-11-21 B1).
                let encoded = BL.toStrict (Binary.encode iface)
                let ifaceFingerprint = FP.ofBytes encoded
                onDisk <- File.readBytes greni
                if recorded == Just ifaceFingerprint
                  then do
                    Monad.unless (onDisk == Just encoded) (File.writeBytesAtomic greni encoded)
                    Reporting.report key Reporting.BDone
                    let local = Details.Local path fingerprint deps lastChange buildID (Just ifaceFingerprint) coreFingerprint
                    return (RSame local iface core docs)
                  else do
                    File.writeBytesAtomic greni encoded
                    Reporting.report key Reporting.BDone
                    let local = Details.Local path fingerprint deps buildID buildID (Just ifaceFingerprint) coreFingerprint
                    return (RNew local iface core docs)
        Left err ->
          return $
            RProblem $
              Error.Module (Src.getName modul) path source err

-- A MODULE'S CORE, ON DISK

-- | @.grenc@ beside @.greni@: the module's Core in C10's wire format (D98).
--
-- __Writing it is what forces the lowering__, which used to be deferred — the
-- 'Core.Module' in a 'Result' carries no bang so that a build generating no
-- code never paid for it. It is paid here now, on every build of every module,
-- and that is a trade the cache makes deliberately: @docs\/m1a-cache.md@ D99
-- has the measurement, and what buys it back is that the next build does not
-- compile the module at all.
--
-- __Nothing a user can write fails to encode any more__ (@docs\/m1b-int.md@
-- §I20): D91's out-of-range @LIntLegacy@ was the one thing that did, and D2's
-- flag day deleted the constructor while D63's range check refuses the literal
-- in the frontend. The @Left@ branch is kept because the encoder can still
-- report an internal invariant, and the policy it implements is the right one
-- either way: such a module simply has no @.grenc@ and is recompiled next
-- time, the same policy 'Gren.Details.writeArtifacts' applies to the
-- dependencies. The cache is allowed to be slower and never allowed to refuse
-- a program that would otherwise have compiled.
--
-- Written to a temporary file and renamed into place, and its fingerprint
-- kept in @d.dat@, which 'readCore' checks: a truncated @.grenc@ can decode
-- as a valid, smaller module, which built with @Success!@ and failed when it
-- ran (review-2026-11-21 B3).
writeCore :: FilePath -> ModuleName.Raw -> Core.Module -> IO (Maybe FP.Fingerprint)
writeCore root name core =
  case Wire.encode core of
    Left _ ->
      do
        File.remove (Dirs.grenc root name)
        return Nothing
    Right encoded ->
      do
        File.writeBytesAtomic (Dirs.grenc root name) encoded
        return (Just (FP.ofBytes encoded))

-- | The module's Core, if it is there, is the file the last finished build
-- recorded, and decodes.
readCore :: FilePath -> ModuleName.Raw -> Maybe FP.Fingerprint -> IO (Maybe Core.Module)
readCore root name recorded =
  do
    maybeEncoded <- File.readBytes (Dirs.grenc root name)
    case maybeEncoded of
      Just encoded
        | recorded == Just (FP.ofBytes encoded) ->
            case Wire.decode encoded of
              Right core -> return (Just core)
              Left _ -> return Nothing
      _ -> return Nothing

-- | Whether a project's own modules are an application's, which may mint a
-- capability that any package declares (D258).
isApplication :: Parse.ProjectType -> Bool
isApplication projectType =
  case projectType of
    Parse.Package _ -> False
    Parse.Application -> True

projectTypeToPkg :: Parse.ProjectType -> Pkg.Name
projectTypeToPkg projectType =
  case projectType of
    Parse.Package pkg -> pkg
    Parse.Application -> Pkg.application

-- WRITE DETAILS

-- | @d.dat@, at the end of a successful build.
--
-- It is written last on purpose: it is the file that says the other four kinds
-- may be believed, so a build that dies part way through leaves artifacts that
-- nothing will trust rather than a claim it did not finish making good on.
writeDetails :: FilePath -> Details.Details -> Map.Map ModuleName.Raw Result -> IO ()
writeDetails root details results =
  File.writeBinaryAtomic (Dirs.details root) $
    Details.toHeader details {Details._locals = Map.foldrWithKey addNewLocal (Details._locals details) results}

addNewLocal :: ModuleName.Raw -> Result -> Map.Map ModuleName.Raw Details.Local -> Map.Map ModuleName.Raw Details.Local
addNewLocal name result locals =
  case result of
    RNew local _ _ _ -> Map.insert name local locals
    RSame local _ _ _ -> Map.insert name local locals
    RCached local _ _ -> Map.insert name local locals
    RNotFound _ -> locals
    RProblem _ -> locals
    RBlocked -> locals
    RForeign _ -> locals
    RKernel -> locals

-- FINALIZE EXPOSED

finalizeExposed :: FilePath -> (Docs.Documentation -> Docs.Documentation) -> DocsGoal docs -> NE.List ModuleName.Raw -> Map.Map ModuleName.Raw Result -> IO (Either Exit.BuildProblem docs)
finalizeExposed root targets docsGoal exposed results =
  case foldr (addImportProblems results) [] (NE.toList exposed) of
    p : ps ->
      return $ Left $ Exit.BuildProjectProblem (Exit.BP_MissingExposed (NE.List p ps))
    [] ->
      case Map.foldr addErrors [] results of
        [] -> Right <$> finalizeDocs targets docsGoal results
        e : es -> return $ Left $ Exit.BuildBadModules root e es

addErrors :: Result -> [Error.Module] -> [Error.Module]
addErrors result errors =
  case result of
    RNew _ _ _ _ -> errors
    RSame _ _ _ _ -> errors
    RCached _ _ _ -> errors
    RNotFound _ -> errors
    RProblem e -> e : errors
    RBlocked -> errors
    RForeign _ -> errors
    RKernel -> errors

addImportProblems :: Map.Map ModuleName.Raw Result -> ModuleName.Raw -> [(ModuleName.Raw, Import.Problem)] -> [(ModuleName.Raw, Import.Problem)]
addImportProblems results name problems =
  case results ! name of
    RNew _ _ _ _ -> problems
    RSame _ _ _ _ -> problems
    RCached _ _ _ -> problems
    RNotFound p -> (name, p) : problems
    RProblem _ -> problems
    RBlocked -> problems
    RForeign _ -> problems
    RKernel -> problems

-- DOCS

data DocsGoal a where
  KeepDocs :: DocsGoal Docs.Documentation
  -- | The documentation and each module's Core, for comparing two versions'
  -- refinements (geng-lang @m4-refine.md@ §RF29, D854).
  KeepDocsAndCore :: DocsGoal (Docs.Documentation, [Core.Module])
  -- | Each module's Core and no documentation, for the refinement checker
  -- over a package built as the project (geng-lang @m4-refine.md@ §RF30, D859).
  KeepCore :: DocsGoal [Core.Module]
  WriteDocs :: FilePath -> DocsGoal ()
  IgnoreDocs :: DocsGoal ()
  -- | The documentation as @geng doc@ reads it, never refused
  -- ('Docs.fromModuleLenient', geng-lang @geng-doc.md@ §DC15.3).
  KeepReadDocs :: DocsGoal Docs.Documentation

-- | Whether a module's documentation is made, and whether a gap in it is a
-- refusal (publishing) or left empty (reading).
data DocsNeed
  = DocsNeed Bool
  | DocsRead

noDocs :: DocsNeed
noDocs =
  DocsNeed False

needsDocs :: DocsNeed -> Bool
needsDocs need =
  case need of
    DocsNeed isNeeded -> isNeeded
    DocsRead -> True

toDocsNeed :: DocsGoal a -> DocsNeed
toDocsNeed goal =
  case goal of
    IgnoreDocs -> DocsNeed False
    WriteDocs _ -> DocsNeed True
    KeepDocs -> DocsNeed True
    KeepDocsAndCore -> DocsNeed True
    KeepCore -> DocsNeed False
    KeepReadDocs -> DocsRead

makeDocs :: DocsNeed -> Can.Module -> Either EDocs.Error (Maybe Docs.Module)
makeDocs DocsRead modul =
  Right (Just (Docs.fromModuleLenient modul))
makeDocs (DocsNeed isNeeded) modul =
  if isNeeded
    then case Docs.fromModule modul of
      Right docs -> Right (Just docs)
      Left err -> Left err
    else Right Nothing

finalizeDocs :: (Docs.Documentation -> Docs.Documentation) -> DocsGoal docs -> Map.Map ModuleName.Raw Result -> IO docs
finalizeDocs targets goal results =
  case goal of
    KeepDocs ->
      return $ targets $ Map.mapMaybe toDocs results
    KeepReadDocs ->
      return $ targets $ Map.mapMaybe toDocs results
    KeepDocsAndCore ->
      return (targets (Map.mapMaybe toDocs results), Map.elems (Map.mapMaybe toCore results))
    KeepCore ->
      return (Map.elems (Map.mapMaybe toCore results))
    WriteDocs path ->
      E.writeUgly path $ Docs.encode $ targets $ Map.mapMaybe toDocs results
    IgnoreDocs ->
      return ()

toCore :: Result -> Maybe Core.Module
toCore result =
  case result of
    RNew _ _ core _ -> Just core
    RSame _ _ core _ -> Just core
    RCached _ _ core -> Just core
    _ -> Nothing

toDocs :: Result -> Maybe Docs.Module
toDocs result =
  case result of
    RNew _ _ _ d -> d
    RSame _ _ _ d -> d
    RCached _ _ _ -> Nothing
    RNotFound _ -> Nothing
    RProblem _ -> Nothing
    RBlocked -> Nothing
    RForeign _ -> Nothing
    RKernel -> Nothing

--------------------------------------------------------------------------------
--------------------------------------------------------------------------------
------ AFTER THIS, EVERYTHING IS ABOUT HANDLING MODULES GIVEN BY FILEPATH ------
--------------------------------------------------------------------------------
--------------------------------------------------------------------------------

-- FIND ROOT

data RootLocation
  = LInside ModuleName.Raw
  | LOutside FilePath

findRoots :: Env -> NE.List FilePath -> IO (Either Exit.BuildProjectProblem (NE.List RootLocation))
findRoots env paths =
  do
    mvars <- traverse (fork . getRootInfo env) paths
    einfos <- traverse readMVar mvars
    return $ checkRoots =<< sequence einfos

checkRoots :: NE.List RootInfo -> Either Exit.BuildProjectProblem (NE.List RootLocation)
checkRoots infos =
  let toOneOrMore loc@(RootInfo absolute _ _) =
        (absolute, OneOrMore.one loc)

      fromOneOrMore loc locs =
        case locs of
          [] -> Right ()
          loc2 : _ -> Left (Exit.BP_MainPathDuplicate (_relative loc) (_relative loc2))
   in fmap (\_ -> fmap _location infos) $
        traverse (OneOrMore.destruct fromOneOrMore) $
          Map.fromListWith OneOrMore.more $
            map toOneOrMore (NE.toList infos)

-- ROOT INFO

data RootInfo = RootInfo
  { _absolute :: FilePath,
    _relative :: FilePath,
    _location :: RootLocation
  }

getRootInfo :: Env -> FilePath -> IO (Either Exit.BuildProjectProblem RootInfo)
getRootInfo env path =
  do
    exists <- File.exists path
    if exists
      then getRootInfoHelp env path =<< Dir.canonicalizePath path
      else return (Left (Exit.BP_PathUnknown path))

getRootInfoHelp :: Env -> FilePath -> FilePath -> IO (Either Exit.BuildProjectProblem RootInfo)
getRootInfoHelp (Env _ _ _ _ srcDirs _ _ _) path absolutePath =
  let (dirs, file) = FP.splitFileName absolutePath
      (final, ext) = FP.splitExtension file
   in if ext /= ".geng"
        then return $ Left $ Exit.BP_WithBadExtension path
        else
          let absoluteSegments = FP.splitDirectories dirs ++ [final]
           in case Maybe.mapMaybe (isInsideSrcDirByPath absoluteSegments) srcDirs of
                [] ->
                  return $ Right $ RootInfo absolutePath path (LOutside path)
                [(_, Right names)] ->
                  do
                    let name = Name.fromChars (List.intercalate "." names)
                    matchingDirs <- filterM (isInsideSrcDirByName names) srcDirs
                    case matchingDirs of
                      d1 : d2 : _ ->
                        do
                          let p1 = AbsoluteSrcDir.addRelative d1 (FP.joinPath names <.> "geng")
                          let p2 = AbsoluteSrcDir.addRelative d2 (FP.joinPath names <.> "geng")
                          return $ Left $ Exit.BP_RootNameDuplicate name p1 p2
                      _ ->
                        return $ Right $ RootInfo absolutePath path (LInside name)
                [(s, Left names)] ->
                  return $ Left $ Exit.BP_RootNameInvalid path s names
                (s1, _) : (s2, _) : _ ->
                  return $ Left $ Exit.BP_WithAmbiguousSrcDir path s1 s2

isInsideSrcDirByName :: [String] -> AbsoluteSrcDir -> IO Bool
isInsideSrcDirByName names srcDir =
  File.exists (AbsoluteSrcDir.addRelative srcDir (FP.joinPath names <.> "geng"))

isInsideSrcDirByPath :: [String] -> AbsoluteSrcDir -> Maybe (FilePath, Either [String] [String])
isInsideSrcDirByPath segments (AbsoluteSrcDir srcDir) =
  case dropPrefix (FP.splitDirectories srcDir) segments of
    Nothing ->
      Nothing
    Just names ->
      if all isGoodName names
        then Just (srcDir, Right names)
        else Just (srcDir, Left names)

isGoodName :: [Char] -> Bool
isGoodName name =
  case name of
    [] ->
      False
    char : chars ->
      Char.isUpper char && all (\c -> Char.isAlphaNum c || c == '_') chars

-- INVARIANT: Dir.canonicalizePath has been run on both inputs
--
dropPrefix :: [FilePath] -> [FilePath] -> Maybe [FilePath]
dropPrefix roots paths =
  case roots of
    [] ->
      Just paths
    r : rs ->
      case paths of
        [] -> Nothing
        p : ps -> if r == p then dropPrefix rs ps else Nothing

-- CRAWL ROOTS

newtype RootStatus
  = SInside ModuleName.Raw

crawlRoot :: Env -> MVar StatusDict -> Sources -> RootLocation -> IO RootStatus
crawlRoot env mvar sources root =
  case root of
    LInside name ->
      crawlRootModule env mvar sources name
    LOutside _ ->
      error "Bad assumption"

crawlRootModule :: Env -> MVar StatusDict -> Sources -> ModuleName.Raw -> IO RootStatus
crawlRootModule env mvar sources root =
  do
    statusMVar <- newEmptyMVar
    statusDict <- takeMVar mvar
    putMVar mvar (Map.insert root statusMVar statusDict)
    putMVar statusMVar =<< crawlRootModuleHelp env mvar sources noDocs root
    return (SInside root)

-- CHECK ROOTS

newtype RootResult
  = RInside ModuleName.Raw

checkRoot :: RootStatus -> IO RootResult
checkRoot rootStatus =
  case rootStatus of
    SInside name ->
      return (RInside name)

-- TO ARTIFACTS

data Root
  = Inside ModuleName.Raw
  | Outside ModuleName.Raw I.Interface Core.Module

toArtifacts :: Env -> Dependencies -> Map.Map ModuleName.Raw Result -> NE.List RootResult -> Either Exit.BuildProblem Artifacts
toArtifacts (Env _ root projectType _ _ _ _ _) foreigns results rootResults =
  case gatherProblemsOrMains results rootResults of
    Left (NE.List e es) ->
      Left (Exit.BuildBadModules root e es)
    Right roots ->
      Right $
        Artifacts (projectTypeToPkg projectType) foreigns roots $
          Map.foldrWithKey addInside (foldr addOutside [] rootResults) results

gatherProblemsOrMains :: Map.Map ModuleName.Raw Result -> NE.List RootResult -> Either (NE.List Error.Module) (NE.List Root)
gatherProblemsOrMains results (NE.List rootResult rootResults) =
  let addResult result (es, roots) =
        case result of
          RInside n -> (es, Inside n : roots)

      errors = Map.foldr addErrors [] results
   in case (rootResult, foldr addResult (errors, []) rootResults) of
        (RInside n, ([], ms)) -> Right (NE.List (Inside n) ms)
        (RInside _, (e : es, _)) -> Left (NE.List e es)

addInside :: ModuleName.Raw -> Result -> [Module] -> [Module]
addInside name result modules =
  case result of
    RNew _ iface core _ -> Fresh name iface core : modules
    RSame _ iface core _ -> Fresh name iface core : modules
    RCached _ mvar core -> Cached name mvar core : modules
    RNotFound _ -> error (badInside name)
    RProblem _ -> error (badInside name)
    RBlocked -> error (badInside name)
    RForeign _ -> modules
    RKernel -> modules

badInside :: ModuleName.Raw -> [Char]
badInside name =
  "Error from `" ++ Name.toChars name ++ "` should have been reported already."

addOutside :: RootResult -> [Module] -> [Module]
addOutside root modules =
  case root of
    RInside _ -> modules
