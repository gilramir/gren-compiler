{-# LANGUAGE OverloadedStrings #-}
{-# OPTIONS_GHC -Wall #-}

module Gren.Details
  ( Details (..),
    Artifacts (..),
    Header (..),
    BuildID,
    ValidOutline (..),
    Dependency (..),
    Local (..),
    Foreign (..),
    givesWay,
    load,
    Interfaces,
    loadInterfaces,
    Cores,
    loadCores,
    targetDrift,
    Kernels,
    loadKernels,
    loadDocs,
    toHeader,
    packageFingerprints,
  )
where

import AST.Canonical qualified as Can
import AST.Source qualified as Src
import Compile qualified
import Control.Concurrent (forkIO)
import Control.Concurrent.MVar (MVar, newEmptyMVar, newMVar, putMVar, readMVar, takeMVar, withMVar)
import Control.Monad (liftM2, liftM4)
import Core.AST qualified as Core
import Core.Target qualified as Target
import Core.Wire qualified as Wire
import Data.Binary (Binary, Get, Put, get, getWord8, put, putWord8)
import Data.ByteString qualified as BS
import Data.ByteString.Builder qualified as BB
import Data.ByteString.Lazy qualified as BSL
import Data.ByteString.Internal (ByteString)
import Data.Either qualified as Either
import Data.List qualified as List
import Data.Map (Map)
import Data.Map qualified as Map
import Data.Map.Merge.Strict qualified as Map
import Data.Map.Utils qualified as Map
import Data.Maybe qualified as Maybe
import Data.Name qualified as Name
import Data.NonEmptyList qualified as NE
import Data.OneOrMore qualified as OneOrMore
import Data.Set qualified as Set
import Data.Word (Word64)
import Directories qualified as Dirs
import File qualified
import Gren.Docs qualified as Docs
import Json.Encode qualified as E
import Gren.Fingerprint (Fingerprint)
import Gren.Fingerprint qualified as FP
import Gren.Compiler.Imports qualified as Imports
import Gren.Interface qualified as I
import Gren.Kernel qualified as Kernel
import Gren.ModuleName qualified as ModuleName
import Gren.Outline (Outline)
import Gren.Outline qualified as Outline
import Gren.Package qualified as Pkg
import Gren.Platform qualified as P
import Gren.Version qualified as V
import Nitpick.Debug qualified as Nitpick
import Parse.Module qualified as Parse
import Reporting.Annotation qualified as A
import Reporting.Doc qualified as D
import Reporting.Error qualified as E
import Reporting.Exit qualified as Exit
import Reporting.Task qualified as Task
import System.Environment qualified as Env
import System.IO qualified as IO
import System.IO.Unsafe (unsafePerformIO)

-- DETAILS

-- | Everything a build needs to know before it starts, and everything it
-- learned last time.
--
-- __There is no @Binary Details@__, and that is deliberate (D98). A 'Details'
-- holds the dependencies' artifacts, which are not the project's to store: they
-- live in a cache shared by every project that compiles the same packages
-- (D101). What @d.dat@ holds is a 'Header', and the two types being different is
-- what stops the artifacts from being written into it by accident or, worse,
-- read back out of it as empty maps. Every 'ArtifactsCached' comment in this
-- file and in "Generate" was about exactly that hazard.
data Details = Details
  { _fingerprint :: Fingerprint,
    _outline :: ValidOutline,
    _buildID :: BuildID,
    _locals :: Map.Map ModuleName.Raw Local,
    _foreigns :: Map.Map ModuleName.Raw Foreign,
    _artifacts :: Artifacts,
    -- | @core@'s own fingerprint ('packageFingerprints'), when @core@ is a
    -- dependency, which is how a build knows whether it is the @core@ the
    -- refinement gate proved (review-2026-11-21 R16; @Generate.Owing.coreProved@).
    _coreFingerprint :: Maybe Fingerprint
  }

-- | What @d.dat@ holds: what the last build of this project learned that this
-- build cannot work out for itself.
--
-- It is a 'Details' without its artifacts and without its foreigns. The
-- artifacts are the dependencies' and live in the shared cache (D101); the
-- foreigns are derived from them and from the project's direct dependencies, so
-- 'verifyDependencies' recomputes them on every build and storing them here
-- would be a second copy that could disagree with the first. What is left is
-- exactly the two things no other source has: the project's own modules'
-- fingerprints and imports, and the build numbers (D99).
data Header = Header
  { _hFingerprint :: Fingerprint,
    _hOutline :: ValidOutline,
    _hBuildID :: BuildID,
    _hLocals :: Map.Map ModuleName.Raw Local
  }

toHeader :: Details -> Header
toHeader (Details fingerprint outline buildID locals _ _ _) =
  Header fingerprint outline buildID locals

type BuildID = Word64

data ValidOutline
  = ValidApp P.Platform (NE.List Outline.SrcDir)
  | -- | The last field is what its @geng.toml@ holds its externs to, the
    -- targets it declares or the ones its runtime implies, which 'Build'
    -- checks the package's own modules against (D321, Dgmk48).
    ValidPkg P.Platform Pkg.Name [ModuleName.Raw] Outline.TargetRule
  deriving (Eq)

-- | A package of the solution, as the front end resolved it.
--
-- '_dep_local' says it was taken from a directory, a @[sources]@ path, rather
-- than reached by a version. Only such a package may call @Debug@ (geng-lang
-- Dnene102): it is a library being worked on from an application, and
-- 'build' refuses a @Debug@ use in any other. It is not in the fingerprint,
-- since it changes nothing that compiling the package produces.
data Dependency = Dependency
  { _dep_outline :: Outline,
    _dep_sources :: Map ModuleName.Raw ByteString,
    _dep_local :: Bool
  }
  deriving (Show)

-- | What the last build knew about one of the project's own modules.
--
-- __Two independent reasons to recompile__, and a cache that keeps only one of
-- them is wrong in a way no test of a single build can see:
--
-- (1) '_source' is the fingerprint of the bytes the module was compiled from
-- (D96). If the bytes the frontend hands us now differ, the module is
-- recompiled. Stock keeps a modification time here and asks the same question
-- of the clock; "Gren.Fingerprint" says why the bytes are the better witness.
--
-- (2) '_lastChange' is the 'BuildID' at which this module's __interface__ last
-- changed, and '_lastCompile' the one at which it was last compiled. They
-- differ when a module is recompiled and its interface comes out the same. A
-- module must be recompiled when its '_lastCompile' is __less than__ the
-- '_lastChange' of anything it imports — which is not the same question as (1),
-- because the module's own source need not have moved. It happens whenever a
-- project has more than one entrypoint: @geng make A@ then @geng make B@ then
-- @geng make A@ again, where B's build changed an interface that A's modules
-- had already been compiled against. Reason (1) sees nothing there at all.
--
-- (3) '_interface' and '_core' are the fingerprints of the @.greni@ and
-- @.grenc@ this build wrote, so the files on disk are believed only if they
-- are the ones a finished build recorded (geng-lang review-2026-11-21 B1, B3).
-- A build that wrote a module's new interface and died before @d.dat@ left
-- that interface on disk, and the next build compared against it, found it
-- the same, and left the module's importers compiled against the old one;
-- and a truncated @.grenc@ can decode as a smaller module. 'Nothing' is a
-- module no finished build recorded.
data Local = Local
  { _path :: FilePath,
    _source :: Fingerprint,
    _deps :: [ModuleName.Raw],
    _lastChange :: BuildID,
    _lastCompile :: BuildID,
    _interface :: Maybe Fingerprint,
    _core :: Maybe Fingerprint
  }

data Foreign
  = Foreign Pkg.Name [Pkg.Name]

-- | The dependencies' artifacts, whether they were just built or just read.
--
-- One constructor, and it used to be two: 'ArtifactsCached' meant "they are on
-- disk somewhere, ask again later", which is why every reader of it returned a
-- 'Maybe' and why "Generate" had a @fromMaybe Map.empty@ standing where a
-- missing dependency would have produced a silently smaller program.
-- 'verifyDependencies' runs on every build and reads or compiles each package,
-- so by the time anything holds a 'Details' the artifacts are in hand. The
-- hazard is gone as a type rather than as a comment.
data Artifacts = Artifacts Interfaces Cores Kernels Docs

-- | Every dependency's documentation, its exposed modules' as @geng doc@
-- reads them ('Docs.fromModuleLenient'), as the JSON @docs.json@ holds,
-- without targets, which need every package's Core ('Docs.withTargets'). Kept
-- as bytes, since only a lookup decodes them (geng-lang @geng-doc.md@ §DC16).
type Docs =
  Map.Map Pkg.Name BS.ByteString

type Interfaces =
  Map.Map ModuleName.Canonical I.DependencyInterface

-- | Every dependency module's Core, on the way to the backend.
--
-- The same route the objects take, for the same reason: M1a re-targets the JS
-- backend onto Core, so Core has to reach 'Generate' for the dependencies and
-- not only for the modules being built. Nothing here is forced by a build that
-- does not generate code — 'Core.Lower.Module' is a pure function behind a lazy
-- field.
type Cores =
  Map.Map ModuleName.Canonical Core.Module

-- | Every kernel module's JavaScript, by its short name — @Array@ for
-- @Gren.Kernel.Array@, which is the name 'Core.Program.kernelName' builds a
-- 'Core.QualName' from.
--
-- C16 keeps kernel JavaScript in the build system and lets only names cross into
-- the IR, and this is where the build system keeps it. It used to be read back
-- out of the @AST.Optimized.GlobalGraph@, which @gatherObjects@ had folded it
-- into — the graph was the only thing that reached "Generate", so everything
-- travelled in it. Now that the backend is Core, a chunk has no reason to go
-- through the old pipeline's data structure to get to the emitter that splices
-- it.
--
-- Only a dependency contributes: a project's own kernel modules are 'RKernel' in
-- "Build", which adds nothing to a root's artifacts, and only @core@ may
-- contain one at all.
type Kernels =
  Map.Map Name.Name [Kernel.Chunk]

-- LOAD ARTIFACTS
--
-- Three accessors, all total. They were three readers returning a 'Maybe' each,
-- because 'ArtifactsCached' meant the file had not been read yet and might not
-- read; 'verifyDependencies' does that reading now.

loadInterfaces :: Details -> Interfaces
loadInterfaces (Details _ _ _ _ _ (Artifacts i _ _ _) _) = i

-- | The dependency modules' Core, on its way to the backend.
loadCores :: Details -> Cores
loadCores (Details _ _ _ _ _ (Artifacts _ c _ _) _) = c

-- | The kernel modules' JavaScript.
loadKernels :: Details -> Kernels
loadKernels (Details _ _ _ _ _ (Artifacts _ _ k _) _) = k

-- | The dependencies' documentation, by package, as JSON.
loadDocs :: Details -> Docs
loadDocs (Details _ _ _ _ _ (Artifacts _ _ _ d) _) = d

-- LOAD -- used by Make, Docs, Repl

-- | The project's details: what @d.dat@ knew if it still applies, and the
-- dependencies' artifacts either way (D96, D101).
--
-- __Two caches, and they are asked different questions.__ @d.dat@ is this
-- project's and is believed only if the whole dependency set and the outline
-- are unmoved, because the project's own modules were compiled against all of
-- it. The dependencies' artifacts are nobody's in particular: each package's
-- file is named by a fingerprint of what went into it, so the question is asked
-- of each package separately and adding a package to a project does not
-- recompile the rest.
load :: FilePath -> Outline.Outline -> Map.Map Pkg.Name Dependency -> IO (Either Exit.Details Details)
load root outline solution =
  let (validOutline, directDeps) =
        case outline of
          Outline.Pkg (Outline.PkgOutline pkg _ _ _ exposed direct _ rootPlatform declared) ->
            (ValidPkg rootPlatform pkg (Outline.flattenExposed exposed) declared, directDependencies pkg direct)
          Outline.App (Outline.AppOutline _ rootPlatform srcDirs direct _ _) ->
            (ValidApp rootPlatform srcDirs, directDependencies Pkg.application direct)
      prints = packageFingerprints solution
      fingerprint = dependencyFingerprint prints
   in do
        header <- readHeader root validOutline fingerprint
        Task.run (verifyDependencies header fingerprint prints validOutline solution directDeps)

-- | @d.dat@, if it describes this project as it is now.
--
-- Two equalities: the 'ValidOutline' it recorded must equal the one this build
-- derives — the platform, the source directories, the exposed list — and its
-- 'Fingerprint' must equal this build's dependency set, byte for byte. Either
-- failing throws away the project's build numbers and its record of what it
-- compiled, which costs one full rebuild of the project's own modules and is
-- never wrong.
--
-- The dependencies' artifacts are __not__ conditional on this file any more,
-- which is the substance of D101: they are named by their own content in a
-- shared cache, so a project whose @d.dat@ went missing still gets them for
-- nothing. Before, @d.dat@ was what said @i.dat@, @c.dat@ and @k.dat@ could be
-- believed, and losing it meant recompiling every dependency.
--
-- Two things upstream needed and this does not. There is no modification-time
-- comparison, because the fingerprint is over the bytes. And there is no
-- @containsLocalDeps@ guard refusing to cache a project with a filesystem-path
-- dependency: a local dependency's sources arrive in the solution like any
-- other's and are fingerprinted like any other's, so the case that had to be
-- excluded is now just a case that invalidates when it changes.
readHeader :: FilePath -> ValidOutline -> Fingerprint -> IO (Maybe Header)
readHeader root validOutline fingerprint =
  do
    maybeHeader <- File.readBinary (Dirs.details root)
    case maybeHeader of
      Just header@(Header oldFingerprint oldOutline _ _)
        | oldFingerprint == fingerprint && oldOutline == validOutline ->
            return (Just header)
      _ ->
        return Nothing

decodeCore :: BS.ByteString -> Maybe Core.Module
decodeCore encoded =
  case Wire.decode encoded of
    Right core -> Just core
    Left _ -> Nothing

encodeCore :: Core.Module -> Maybe BS.ByteString
encodeCore core =
  case Wire.encode core of
    Right bytes -> Just bytes
    Left _ -> Nothing

-- FINGERPRINTS

-- | Every package's artifact fingerprint: what it was compiled from, as a
-- number (D101).
--
-- One package's fingerprint is its name, its version, the parts of its
-- manifest that reach its artifacts ('manifestOf'), every byte of every one
-- of its sources, and then __the fingerprints of the packages it is compiled
-- against__, all length-prefixed and in ascending order. That last part is what
-- makes it a Merkle hash rather than a checksum of a directory, and it is what
-- makes the number the right name for a file in a cache shared by every project
-- on the machine: two projects that resolve @core@ to the same
-- version but resolve something it depends on differently compile two different
-- @core@s, and they must not be handed each other's.
--
-- Ascending order is C6's discipline and it is not decoration — @Map.toAscList@
-- is the only thing that makes this reproducible across two runs that solved
-- the dependency graph in different orders.
--
-- __Only the direct dependencies are folded in__, because that is what
-- 'build' compiles a package against; the indirect ones reach the number
-- through the direct ones' fingerprints, which is the whole point of the shape.
--
-- The definition is recursive through the map it is defining, so it relies on
-- the dependency graph being acyclic — a cycle diverges. That is not a new
-- assumption: 'build' already waits on an 'MVar' per package and would deadlock
-- on the same graph.
packageFingerprints :: Map.Map Pkg.Name Dependency -> Map.Map Pkg.Name Fingerprint
packageFingerprints solution =
  prints
  where
    prints = Map.mapWithKey one solution

    one pkg (Dependency outline sources _) =
      let named = FP.chars (Pkg.toChars pkg) FP.empty
          versioned = FP.chars (V.toChars (versionOf outline)) named
          manifested = manifestOf outline versioned
          sourced = List.foldl' oneModule manifested (Map.toAscList sources)
       in List.foldl' oneDep sourced (Map.toAscList (Map.intersection prints (depsOf outline)))

    oneModule acc (name, source) =
      FP.bytes source (FP.chars (ModuleName.toChars name) acc)

    oneDep acc (pkg, fingerprint) =
      FP.fingerprint fingerprint (FP.chars (Pkg.toChars pkg) acc)

-- | What of a package's manifest decides what compiling it produces (D911):
-- its exposed modules, which are where the crawl starts and which interfaces
-- the artifacts make public, and its platform, which 'compile' is handed. The
-- exposed modules go in ascending order, as many as there are first, since
-- their grouping and order in @geng.toml@ are documentation. A manifest's
-- @target@ is not here: it is checked against the artifacts each time they are
-- read (D321), and the rest of the manifest does not reach them.
manifestOf :: Outline -> Fingerprint -> Fingerprint
manifestOf outline acc =
  case outline of
    Outline.Pkg pkgOutline ->
      let exposed = List.sort (Outline.flattenExposed (Outline._pkg_exposed pkgOutline))
          counted = FP.word64 (fromIntegral (length exposed)) acc
          listed = List.foldl' (\a name -> FP.chars (ModuleName.toChars name) a) counted exposed
       in FP.chars (P.toChars (Outline._pkg_platform pkgOutline)) listed
    Outline.App _ -> acc

-- | A dependency that is an application has no version and no dependencies of
-- its own worth reading: 'build' rejects it a moment later. Answering here
-- rather than failing keeps the fingerprint total.
versionOf :: Outline -> V.Version
versionOf outline =
  case outline of
    Outline.Pkg pkgOutline -> Outline._pkg_version pkgOutline
    Outline.App _ -> V.one

-- | The names of a package's direct dependencies, which is all the fingerprint
-- wants: what they resolved to is in their own fingerprints.
depsOf :: Outline -> Map.Map Pkg.Name ()
depsOf outline =
  case outline of
    Outline.Pkg pkgOutline -> directDependencies (Outline._pkg_name pkgOutline) (Outline._pkg_deps pkgOutline)
    Outline.App _ -> Map.empty

-- | What a project is compiled against: the dependencies its manifest lists,
-- and @core@, which no manifest lists because every project has it (K7, D297).
-- @core@ is the one package that is not compiled against itself.
--
-- The front end puts @core@ in the solution, from beside its own install or
-- from @GENG_CORE@. This is the other half: without it @core@ would be compiled
-- and then left out of every package's interfaces, and the first @import Array@
-- would not find a module.
directDependencies :: Pkg.Name -> Map.Map Pkg.Name a -> Map.Map Pkg.Name ()
directDependencies pkg deps =
  let listed = Map.map (const ()) deps
   in if pkg == Pkg.core
        then listed
        else Map.insert Pkg.core () listed

-- | The whole dependency set as one number, for @d.dat@: every package's
-- fingerprint, named and in ascending order.
--
-- It is what says the project's own record of what it compiled still applies.
-- A project's modules are compiled against the dependencies' interfaces, so any
-- of them moving invalidates all of them — which is a coarser question than the
-- one 'packageFingerprints' answers, and answering it by folding those numbers
-- rather than by walking every source again is why the walk happens once.
dependencyFingerprint :: Map.Map Pkg.Name Fingerprint -> Fingerprint
dependencyFingerprint prints =
  List.foldl' onePackage FP.empty (Map.toAscList prints)
  where
    onePackage acc (pkg, fingerprint) =
      FP.fingerprint fingerprint (FP.chars (Pkg.toChars pkg) acc)

type Task a = Task.Task Exit.Details a

-- FORK

fork :: IO a -> IO (MVar a)
fork work =
  do
    mvar <- newEmptyMVar
    _ <- forkIO $ putMVar mvar =<< work
    return mvar

-- VERIFY DEPENDENCIES

-- | Every dependency's artifacts, each one read from the shared cache or
-- compiled and written there (D101).
--
-- __Every build runs this__, warm or cold, which it did not before: there was a
-- 'reuse' path that read three project-local files and skipped the whole thing.
-- The three files are gone and so is the second path, because the question they
-- answered — "are the dependencies' artifacts still good" — is now asked of
-- each package's own file name rather than of the project's @d.dat@. One path
-- is the point of the change and not a side effect of it: the branch that
-- skipped this was the branch that could not notice a package it had not
-- compiled.
--
-- The build numbers and the project's own module records come from @d.dat@ when
-- it still describes this project and are started over when it does not. The
-- foreigns are computed here in both cases; 'Header' no longer stores them.
verifyDependencies :: Maybe Header -> Fingerprint -> Map.Map Pkg.Name Fingerprint -> ValidOutline -> Map.Map Pkg.Name Dependency -> Map.Map Pkg.Name a -> Task Details
verifyDependencies header fingerprint prints outline solution directDeps =
  Task.eio id $
    do
      cache <- Dirs.getArtifactCache
      mvar <- newEmptyMVar
      mvars <- Map.traverseWithKey (\k (p, v) -> fork (build cache mvar p k v)) (Map.intersectionWith (,) prints solution)
      putMVar mvar mvars
      deps <- traverse readMVar mvars
      case sequence deps of
        Left _ ->
          do
            home <- Dirs.getGengHome
            return $
              Left $
                Exit.DetailsBadDeps home $
                  Maybe.catMaybes $
                    Either.lefts $
                      Map.elems deps
        Right artifacts ->
          let ifaces = Map.foldrWithKey (addInterfaces directDeps) Map.empty artifacts
              cores = Map.foldrWithKey addCores Map.empty artifacts
              kernels = Map.foldr addKernels Map.empty artifacts
              docs = Map.map _docs artifacts
              foreigns = Map.map (OneOrMore.destruct Foreign) $ Map.foldrWithKey gatherForeigns Map.empty $ Map.intersection artifacts directDeps
              (buildID, locals) =
                case header of
                  Just (Header _ _ lastID lastLocals) -> (lastID + 1, lastLocals)
                  Nothing -> (0, Map.empty)
           in return $ Right $ Details fingerprint outline buildID locals foreigns (Artifacts ifaces cores kernels docs) (Map.lookup Pkg.core prints)

addCores :: Pkg.Name -> DepArtifacts -> Cores -> Cores
addCores pkg (DepArtifacts _ cores _ _) acc =
  Map.union acc (Map.mapKeysMonotonic (ModuleName.Canonical pkg) cores)

-- | A kernel module's short name is its whole identity — @Gren.Kernel.Array@ is
-- @Array@ in every package that could define one — so these merge by name and
-- not by package.
addKernels :: DepArtifacts -> Kernels -> Kernels
addKernels (DepArtifacts _ _ kernels _) acc =
  Map.union acc kernels

addInterfaces :: Map.Map Pkg.Name a -> Pkg.Name -> DepArtifacts -> Interfaces -> Interfaces
addInterfaces directDeps pkg (DepArtifacts ifaces _ _ _) dependencyInterfaces =
  Map.union dependencyInterfaces $
    Map.mapKeysMonotonic (ModuleName.Canonical pkg) $
      if Map.member pkg directDeps
        then ifaces
        else Map.map I.privatize ifaces

gatherForeigns :: Pkg.Name -> DepArtifacts -> Map.Map ModuleName.Raw (OneOrMore.OneOrMore Pkg.Name) -> Map.Map ModuleName.Raw (OneOrMore.OneOrMore Pkg.Name)
gatherForeigns pkg (DepArtifacts ifaces _ _ _) foreigns =
  let isPublic di =
        case di of
          I.Public _ -> Just (OneOrMore.one pkg)
          I.Private _ _ _ -> Nothing
   in Map.unionWith OneOrMore.more foreigns (Map.mapMaybe isPublic ifaces)

-- VERIFY DEPENDENCY

-- | One dependency's artifacts, keyed by raw module name. 'Artifacts' is the
-- whole set, keyed canonically.
data DepArtifacts = DepArtifacts
  { _ifaces :: Map.Map ModuleName.Raw I.DependencyInterface,
    _cores :: Map.Map ModuleName.Raw Core.Module,
    _kernels :: Kernels,
    -- | The exposed modules' documentation, as JSON ('Docs').
    _docs :: BS.ByteString
  }

type Dep =
  Either (Maybe Exit.DetailsBadDep) DepArtifacts

-- THE SHARED FILE

-- | One package's artifacts as they sit on disk, which is a 'DepArtifacts' with
-- its Core in C10's wire format instead of in memory.
--
-- The two types are separate for the reason 'Details' and 'Header' are: the
-- thing that is written is not the thing that is used, and saying so in the
-- types is what stops a field from being dropped on the way out and returned
-- empty on the way in. That is exactly what the @Binary DepArtifacts@ instance
-- this replaces used to do to '_cores'.
--
-- Core is not given a @Binary@ instance to suit this file. It has a format of
-- record, a schema, and a gate that holds two codecs to it (C10, D90); a second
-- encoding written for the cache would be a format nobody checked.
data Cached = Cached
  { _cached_ifaces :: Map.Map ModuleName.Raw I.DependencyInterface,
    _cached_cores :: Map.Map ModuleName.Raw BS.ByteString,
    _cached_kernels :: Kernels,
    _cached_docs :: BS.ByteString
  }

readDepArtifacts :: FilePath -> IO (Maybe DepArtifacts)
readDepArtifacts path =
  do
    cached <- File.readBinary path
    case cached of
      Nothing ->
        return Nothing
      Just (Cached ifaces encoded kernels docs) ->
        return (DepArtifacts ifaces <$> traverse decodeCore encoded <*> pure kernels <*> pure docs)

-- | __A module whose Core will not encode stops the file being written at
-- all__, rather than being quietly left out. Since D2's flag day nothing a user
-- can write does that (@docs\/m1b-int.md@ §I20) — D91's out-of-range
-- @LIntLegacy@ was the one thing, and the constructor is gone — so what is left
-- is an internal invariant. No file means no reuse next time, which is the
-- honest outcome either way: slower, never wrong.
--
-- Written by rename ('File.writeBinaryAtomic'), because this directory is
-- shared with every other build on the machine and two of them compiling the
-- same package at the same moment is ordinary rather than a mistake.
writeDepArtifacts :: FilePath -> DepArtifacts -> IO ()
writeDepArtifacts path (DepArtifacts ifaces cores kernels docs) =
  case traverse encodeCore cores of
    Nothing -> return ()
    Just encoded -> File.writeBinaryAtomic path (Cached ifaces encoded kernels docs)

-- BUILD

-- | One dependency: read from the shared cache, or compiled and put there.
--
-- __A hit does not wait for anything.__ The compile path below blocks on every
-- direct dependency's 'MVar', because it needs their interfaces; the cached
-- path needs nothing but a file name, and that file name already accounts for
-- what those dependencies are (D101). So a project whose packages are all
-- cached reads them all at once, and one whose bottom package changed waits
-- only where a real compile waits.
--
-- The order — read, then compile, then write — is why a damaged file in the
-- shared cache is a slow build and not a wrong one: 'File.readBinary' answers
-- 'Nothing' for anything it cannot decode, and this compiles it again.
build :: Dirs.ArtifactCache -> MVar (Map.Map Pkg.Name (MVar Dep)) -> Fingerprint -> Pkg.Name -> Dependency -> IO Dep
build cache depsMVar fingerprint pkg (Dependency outline sources local) =
  case outline of
    (Outline.App _) ->
      do
        return $ Left $ Just $ Exit.BD_BadBuild pkg Nothing (Just "it is an application, and only a package can be a dependency")
    (Outline.Pkg (Outline.PkgOutline _ _ _ version exposed deps _ platform declared)) ->
      do
        let path = Dirs.packageArtifacts cache pkg version fingerprint
        cached <- readDepArtifacts path
        built <-
          case cached of
            Just artifacts ->
              return $ case targetDrift pkg declared (_cores artifacts) of
                Just drift -> Left (Just (Exit.BD_TargetDrift drift))
                Nothing -> Right artifacts
            Nothing -> compileDep path depsMVar pkg version sources exposed deps platform declared
        return (built >>= refuseDebug local pkg version)

-- | A package reached by a version may not call @Debug@ (geng-lang Dnene102,
-- @syntax.md@ S8): its user did not write that call and cannot remove it, and
-- an impure call typed as pure is not something a release may carry. Asked of
-- the artifacts, cached or not, as 'targetDrift' is, so that a package's
-- refusal does not depend on whether it happened to be in the cache. A
-- package taken from a @[sources]@ path may, in a development build; an
-- optimized build refuses it there ('Generate.checkForDebugUses').
refuseDebug :: Bool -> Pkg.Name -> V.Version -> DepArtifacts -> Dep
refuseDebug local pkg version artifacts =
  case Map.keys (Map.filter Nitpick.hasDebugUses (_cores artifacts)) of
    m : ms
      | not local -> Left (Just (Exit.BD_DebugUses pkg version (m : ms)))
    _ -> Right artifacts

-- | A package's modules, compiled, and checked against the targets its
-- @geng.toml@ declares before anything is written to the cache (D50, D321).
--
-- A cached package is checked too, from the Core its artifacts hold. The
-- artifacts are named for the package's sources and not its manifest, so a
-- @target@ edited after they were written would otherwise pass unchecked
-- (§MF9.4).
compileDep :: FilePath -> MVar (Map.Map Pkg.Name (MVar Dep)) -> Pkg.Name -> V.Version -> Map.Map ModuleName.Raw ByteString -> Outline.Exposed -> Map.Map Pkg.Name a -> P.Platform -> Outline.TargetRule -> IO Dep
compileDep path depsMVar pkg version sources exposed deps platform declared =
  do
    allDeps <- readMVar depsMVar
    directDeps <- traverse readMVar (Map.intersection allDeps (directDependencies pkg deps))
    case sequence directDeps of
      Left _ ->
        do
          return $ Left Nothing
      Right directArtifacts ->
        do
          let foreignDeps = gatherForeignInterfaces directArtifacts
          let exposedDict = Map.fromKeys (const ()) (Outline.flattenExposed exposed)
          let docsStatus = DocsNeeded
          let authorizedForKernelCode = Pkg.isKernel pkg
          mvar <- newEmptyMVar
          mvars <- Map.traverseWithKey (const . fork . crawlModule foreignDeps sources mvar pkg docsStatus authorizedForKernelCode Nothing) exposedDict
          putMVar mvar mvars
          mapM_ readMVar mvars
          maybeStatuses <- traverse readMVar =<< readMVar mvar
          case sequence maybeStatuses of
            Left (CrawlCorruption why) ->
              do
                return $ Left $ Just $ Exit.BD_BadBuild pkg (Just version) (Just why)
            Left CrawlUnsignedKernelCode ->
              do
                return $ Left $ Just $ Exit.BD_UnsignedBuild pkg version
            Right statuses ->
              do
                rmvar <- newEmptyMVar
                rmvars <- traverse (fork . compile platform pkg rmvar) statuses
                putMVar rmvar rmvars
                maybeResults <- traverse readMVar rmvars
                case sequence maybeResults of
                  Nothing ->
                    do
                      -- With @GENG_DEP_ERRORS@ set, 'reportDepError' has
                      -- printed them already, and the report says so rather
                      -- than asking for the variable that is set.
                      shown <- depErrorPath pkg
                      let why = fmap (const "one of its modules does not compile, and its errors are above") shown
                      return $ Left $ Just $ Exit.BD_BadBuild pkg (Just version) why
                  Just results ->
                    let ifaces = gatherInterfaces exposedDict results
                        cores = gatherCores results
                        kernels = gatherKernels results
                        docs = encodeDocs (Map.intersection (Map.mapMaybe getDocs results) exposedDict)
                        artifacts = DepArtifacts ifaces cores kernels docs
                     in case targetDrift pkg declared cores of
                          Just drift ->
                            return $ Left $ Just $ Exit.BD_TargetDrift drift
                          Nothing ->
                            do
                              writeDepArtifacts path artifacts
                              return (Right artifacts)

-- | What is wrong with a package's targets, if anything (D318, Dgmk48). A
-- declared @target@ must be what its externs serve: the targets it declares
-- and does not serve, each with the declarations that are why, and the ones it
-- serves and does not declare. With none declared, its externs must serve at
-- least what its runtime implies, and the ones they do not are the drift.
targetDrift :: Pkg.Name -> Outline.TargetRule -> Map.Map ModuleName.Raw Core.Module -> Maybe Exit.TargetDrift
targetDrift pkg rule cores =
  case rule of
    Outline.Declared targets
      | targets == derived -> Nothing
      | otherwise ->
          Just $
            Exit.TargetDrift
              pkg
              targets
              derived
              (refusedOf (Set.difference targets derived))
    Outline.Implied runtime targets
      | Set.isSubsetOf targets derived -> Nothing
      | otherwise ->
          Just $
            Exit.TargetUndeclared
              pkg
              runtime
              targets
              derived
              (refusedOf (Set.difference targets derived))
  where
    canonical = Map.mapKeys (ModuleName.Canonical pkg) cores
    derived = Target.packageTargets cores
    refusedOf missing =
      [ (target, Target.refusals target canonical)
      | target <- Set.toAscList missing
      ]

-- | A 'Outline.TargetRule' in @d.dat@.
putRule :: Outline.TargetRule -> Put
putRule rule =
  case rule of
    Outline.Declared targets -> putWord8 0 >> put (map fromEnum (Set.toAscList targets))
    Outline.Implied runtime targets -> putWord8 1 >> put runtime >> put (map fromEnum (Set.toAscList targets))

getRule :: Get Outline.TargetRule
getRule =
  do
    tag <- getWord8
    case tag of
      0 -> Outline.Declared . Set.fromList . map toEnum <$> (get :: Get [Int])
      1 -> Outline.Implied <$> get <*> (Set.fromList . map toEnum <$> (get :: Get [Int]))
      _ -> fail "binary encoding of TargetRule was corrupted"

-- GATHER

-- | The Core of every module in this package that has any.
--
-- Kernel modules have none: they never reach 'Compile.compile', because their
-- JavaScript is spliced in as chunks rather than compiled from Gren.
-- | A module's documentation, made as it compiled ('makeDocs').
getDocs :: Result -> Maybe Docs.Module
getDocs result =
  case result of
    RLocal _ _ docs -> docs
    RForeign _ -> Nothing
    RKernelLocal _ -> Nothing
    RKernelForeign -> Nothing

encodeDocs :: Docs.Documentation -> BS.ByteString
encodeDocs =
  BSL.toStrict . BB.toLazyByteString . E.encodeUgly . Docs.encode

gatherCores :: Map.Map ModuleName.Raw Result -> Map.Map ModuleName.Raw Core.Module
gatherCores = Map.mapMaybe getCore

getCore :: Result -> Maybe Core.Module
getCore result =
  case result of
    RLocal _ core _ -> Just core
    RForeign _ -> Nothing
    RKernelLocal _ -> Nothing
    RKernelForeign -> Nothing

-- | The kernel modules' chunks, keyed by short name.
gatherKernels :: Map.Map ModuleName.Raw Result -> Kernels
gatherKernels results =
  Map.fromList
    [ (Name.getKernel name, chunks)
    | (name, RKernelLocal chunks) <- Map.toList results
    ]

gatherInterfaces :: Map.Map ModuleName.Raw () -> Map.Map ModuleName.Raw Result -> Map.Map ModuleName.Raw I.DependencyInterface
gatherInterfaces exposed artifacts =
  let onLeft = Map.mapMissing (error "compiler bug manifesting in Gren.Details.gatherInterfaces")
      onRight = Map.mapMaybeMissing (\_ iface -> toLocalInterface I.private iface)
      onBoth = Map.zipWithMaybeMatched (\_ () iface -> toLocalInterface I.public iface)
   in Map.merge onLeft onRight onBoth exposed artifacts

toLocalInterface :: (I.Interface -> a) -> Result -> Maybe a
toLocalInterface func result =
  case result of
    RLocal iface _ _ -> Just (func iface)
    RForeign _ -> Nothing
    RKernelLocal _ -> Nothing
    RKernelForeign -> Nothing

-- GATHER FOREIGN INTERFACES

data ForeignInterface
  = ForeignAmbiguous
  | ForeignSpecific I.Interface

-- | The packages a module name can still mean once core gives way: a module
-- of core that is not one of the default imports is taken over by any other
-- module of its name, the importer's own or another dependency's, as a module
-- of the rest of the standard library is by never being taken into the build
-- (geng-lang gren-open-issues.md Dnene137). Gren and Elm refuse every such
-- name, 45 of them for Geng's core. Empty when only core had it.
givesWay :: ModuleName.Raw -> [Pkg.Name] -> [Pkg.Name]
givesWay name pkgs
  | name `elem` Imports.defaultNames = pkgs
  | otherwise = filter (/= Pkg.core) pkgs

gatherForeignInterfaces :: Map.Map Pkg.Name DepArtifacts -> Map.Map ModuleName.Raw ForeignInterface
gatherForeignInterfaces directArtifacts =
  Map.mapWithKey (\name -> OneOrMore.destruct (finalize name)) $
    Map.foldrWithKey gather Map.empty directArtifacts
  where
    -- Core's module gives way to another dependency's here, and is kept when
    -- it is the only one, so that 'crawlModule' sees it and lets the
    -- package's own module take its name.
    finalize :: ModuleName.Raw -> I.Interface -> [I.Interface] -> ForeignInterface
    finalize name i is =
      case filter (\x -> I._home x `elem` givesWay name [I._home x]) (i : is) of
        [one] -> ForeignSpecific one
        [] ->
          case i : is of
            [one] -> ForeignSpecific one
            _ -> ForeignAmbiguous
        _ : _ : _ -> ForeignAmbiguous

    gather :: Pkg.Name -> DepArtifacts -> Map.Map ModuleName.Raw (OneOrMore.OneOrMore I.Interface) -> Map.Map ModuleName.Raw (OneOrMore.OneOrMore I.Interface)
    gather _ (DepArtifacts ifaces _ _ _) buckets =
      Map.unionWith OneOrMore.more buckets (Map.mapMaybe isPublic ifaces)

    isPublic :: I.DependencyInterface -> Maybe (OneOrMore.OneOrMore I.Interface)
    isPublic di =
      case di of
        I.Public iface -> Just (OneOrMore.one iface)
        I.Private _ _ _ -> Nothing

-- CRAWL

type StatusDict =
  Map.Map ModuleName.Raw (MVar (Either CrawlError Status))

data Status
  = -- | The source bytes ride along only so that a compile error in a
    -- dependency can be /reported/ — see 'reportDepError'. Nothing else reads
    -- them.
    SLocal DocsStatus (Map.Map ModuleName.Raw ()) Src.Module ByteString
  | SForeign I.Interface
  | SKernelLocal [Kernel.Chunk]
  | SKernelForeign

-- | Why a dependency's modules could not all be found. 'CrawlCorruption'
-- says which module and what is wrong with it, since it is the whole of what
-- the person building is told: it was a bare constructor, and a package
-- whose module imports one that does not exist was reported as the same
-- guess about version ranges as a type error, naming no module at all.
data CrawlError
  = CrawlUnsignedKernelCode
  | CrawlCorruption String

-- | The module a package names, found: its own, a dependency's, or a kernel
-- module. @importer@ is the module that imports it, or 'Nothing' for a module
-- the package exposes, and is there so that a module that cannot be found is
-- reported with where it was asked for.
crawlModule :: Map.Map ModuleName.Raw ForeignInterface -> Map.Map ModuleName.Raw ByteString -> MVar StatusDict -> Pkg.Name -> DocsStatus -> Bool -> Maybe ModuleName.Raw -> ModuleName.Raw -> IO (Either CrawlError Status)
crawlModule foreignDeps sources mvar pkg docsStatus authorizedForKernelCode importer name =
  case (Map.lookup name foreignDeps, Map.lookup name sources) of
    (Just ForeignAmbiguous, _) ->
      return $ Left $ CrawlCorruption $
        "more than one of its dependencies has a module named " ++ ModuleName.toChars name ++ importedBy importer
    (Just (ForeignSpecific iface), Nothing) ->
      return $ Right (SForeign iface)
    (Just (ForeignSpecific iface), Just bytes)
      | null (givesWay name [I._home iface]) ->
          crawlFile foreignDeps sources mvar pkg docsStatus authorizedForKernelCode name bytes
    (Just (ForeignSpecific _), Just _) ->
      return $ Left $ CrawlCorruption $
        ModuleName.toChars name ++ " is both one of its own modules and a module of one of its dependencies"
    (_, Just bytes) ->
      if Pkg.isKernel pkg && Name.isKernel name
        then
          if authorizedForKernelCode
            then crawlKernel foreignDeps sources mvar pkg bytes
            else return $ Left CrawlUnsignedKernelCode
        else crawlFile foreignDeps sources mvar pkg docsStatus authorizedForKernelCode name bytes
    (Nothing, Nothing) ->
      if Pkg.isKernel pkg && Name.isKernel name && authorizedForKernelCode
        then return $ Right SKernelForeign
        else return $ Left $ CrawlCorruption $
          case importer of
            Nothing ->
              "it exposes a module named " ++ ModuleName.toChars name ++ ", and has no such module"
            Just _ ->
              "neither it nor any of its dependencies has a module named " ++ ModuleName.toChars name ++ importedBy importer

-- | Where a module that could not be found was imported, for a reason.
importedBy :: Maybe ModuleName.Raw -> String
importedBy importer =
  case importer of
    Nothing -> ""
    Just from -> ", which " ++ ModuleName.toChars from ++ " imports"

crawlFile :: Map.Map ModuleName.Raw ForeignInterface -> Map.Map ModuleName.Raw ByteString -> MVar StatusDict -> Pkg.Name -> DocsStatus -> Bool -> ModuleName.Raw -> ByteString -> IO (Either CrawlError Status)
crawlFile foreignDeps sources mvar pkg docsStatus authorizedForKernelCode expectedName bytes =
  case Parse.fromByteString (Parse.Package pkg) bytes of
    Right modul@(Src.Module (Just (A.At _ actualName)) _ _ imports _ _ _ _ _ _ _ _ _ _ _ _ _) | expectedName == actualName ->
      do
        deps <- crawlImports foreignDeps sources mvar pkg authorizedForKernelCode (Just expectedName) (fmap snd imports)
        return (Right (SLocal docsStatus deps modul bytes))
    Left err ->
      do
        -- A dependency that does not *parse* is as silent as one that does not
        -- typecheck, and reaches the user as the same guess about version
        -- ranges. Same escape hatch, same reason.
        reportDepError pkg expectedName bytes (E.BadSyntax err)
        shown <- depErrorPath pkg
        return $ Left $ CrawlCorruption $
          "its module " ++ ModuleName.toChars expectedName ++ " does not parse" ++ maybe "" (const ", and the error is above") shown
    Right (Src.Module (Just (A.At _ actualName)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ->
      return $ Left $ CrawlCorruption $
        "the file of its module " ++ ModuleName.toChars expectedName ++ " says it is module " ++ ModuleName.toChars actualName
    Right _ ->
      return $ Left $ CrawlCorruption $
        "the file of its module " ++ ModuleName.toChars expectedName ++ " has no module header"

crawlImports :: Map.Map ModuleName.Raw ForeignInterface -> Map.Map ModuleName.Raw ByteString -> MVar StatusDict -> Pkg.Name -> Bool -> Maybe ModuleName.Raw -> [Src.Import] -> IO (Map.Map ModuleName.Raw ())
crawlImports foreignDeps sources mvar pkg authorizedForKernelCode importer imports =
  do
    statusDict <- takeMVar mvar
    let deps = Map.fromList (map (\i -> (Src.getImportName i, ())) imports)
    let news = Map.difference deps statusDict
    mvars <- Map.traverseWithKey (const . fork . crawlModule foreignDeps sources mvar pkg DocsNotNeeded authorizedForKernelCode importer) news
    putMVar mvar (Map.union mvars statusDict)
    mapM_ readMVar mvars
    return deps

crawlKernel :: Map.Map ModuleName.Raw ForeignInterface -> Map.Map ModuleName.Raw ByteString -> MVar StatusDict -> Pkg.Name -> ByteString -> IO (Either CrawlError Status)
crawlKernel foreignDeps sources mvar pkg bytes =
  case Kernel.fromByteString pkg (Map.mapMaybe getDepHome foreignDeps) bytes of
    Nothing ->
      return $ Left $ CrawlCorruption "one of its kernel modules does not parse"
    Just (Kernel.Content imports chunks) ->
      do
        _ <- crawlImports foreignDeps sources mvar pkg True Nothing imports
        return (Right (SKernelLocal chunks))

getDepHome :: ForeignInterface -> Maybe Pkg.Name
getDepHome fi =
  case fi of
    ForeignSpecific (I.Interface pkg _ _ _ _ _ _ _ _) -> Just pkg
    ForeignAmbiguous -> Nothing

-- COMPILE

data Result
  = -- | The 'Core.Module' field carries no bang: a build that generates no code
    -- never forces it, and lowering a module it is not going to use would be
    -- the one cost this plumbing could have added.
    RLocal !I.Interface Core.Module (Maybe Docs.Module)
  | RForeign I.Interface
  | RKernelLocal [Kernel.Chunk]
  | RKernelForeign

compile :: P.Platform -> Pkg.Name -> MVar (Map.Map ModuleName.Raw (MVar (Maybe Result))) -> Status -> IO (Maybe Result)
compile platform pkg mvar status =
  case status of
    SLocal docsStatus deps modul bytes ->
      do
        resultsDict <- readMVar mvar
        maybeResults <- traverse readMVar (Map.intersection resultsDict deps)
        case sequence maybeResults of
          Nothing ->
            return Nothing
          Just results ->
            let importedIfaces = Map.mapMaybe getInterface results
             in case Compile.compile platform False pkg importedIfaces modul of
                  Left err ->
                    do
                      reportDepError pkg (maybe (Name.fromChars "?") A.toValue (Src._name modul)) bytes err
                      return Nothing
                  Right (Compile.Artifacts canonical annotations _nodeTypes core) ->
                    let ifaces = I.fromModule pkg importedIfaces canonical annotations
                        docs = makeDocs docsStatus canonical
                     in return (Just (RLocal ifaces core docs))
    SForeign iface ->
      return (Just (RForeign iface))
    SKernelLocal chunks ->
      return (Just (RKernelLocal chunks))
    SKernelForeign ->
      return (Just RKernelForeign)

-- | Print a dependency's compile error, when @GENG_DEP_ERRORS@ asks for it.
--
-- A dependency that fails to compile is reported as
-- @PROBLEM BUILDING DEPENDENCIES@ and __nothing else__: the error is discarded
-- here, and the message that reaches the user names the package and says it
-- "probably means it has package constraints that are too wide", which is a
-- guess and is wrong every time the package is a vendored working tree.
-- `docs/m1b-classes.md` §G30 cost three separate detours to that message in
-- one day, and D132 was found in spite of it rather than because of it.
--
-- Behind an environment variable rather than always on, because a published
-- package failing to compile really is a packaging problem for the person who
-- is only trying to build their program, and pages of someone else's type
-- errors would bury that. For anyone working on `core` it is the only way to
-- see what is wrong.
--
-- The project's own packages are the exception (geng-lang @workspaces.md@
-- Dnene126): one taken from a path in the project's repository is code the
-- person building wrote, and its errors are printed as the application's
-- are, under its file's path, with no variable set.
reportDepError :: Pkg.Name -> ModuleName.Raw -> ByteString -> E.Error -> IO ()
reportDepError pkg name bytes err =
  do
    wanted <- depErrorPath pkg
    case wanted of
      Nothing ->
        return ()
      Just pathOf ->
        withMVar depErrorLock $ \_ ->
          do
            D.toAnsi IO.stderr (E.toDoc "." (E.Module name (pathOf name) bytes err) [])
            IO.hFlush IO.stderr

-- | Whether a dependency's errors are printed, and the path each module's is
-- printed under: its file's, for one of the project's own packages, which
-- the frontend names in @GENG_OWN_PACKAGES@, a line for each with its name,
-- a tab and its directory; the package and module for any other, when
-- @GENG_DEP_ERRORS@ is set.
depErrorPath :: Pkg.Name -> IO (Maybe (ModuleName.Raw -> FilePath))
depErrorPath pkg =
  do
    listed <- Env.lookupEnv "GENG_OWN_PACKAGES"
    let own =
          lookup (Pkg.toChars pkg)
            [ (name, drop 1 dir) | line <- lines (Maybe.fromMaybe "" listed), let (name, dir) = break (== '\t') line ]
    case own of
      Just dir ->
        return $ Just $ \name -> dir ++ "/src/" ++ ModuleName.toFilePath name ++ ".geng"
      Nothing ->
        do
          wanted <- Env.lookupEnv "GENG_DEP_ERRORS"
          return $ fmap (const (\name -> Pkg.toChars pkg ++ "/" ++ ModuleName.toChars name)) wanted

-- | One report at a time. A package's modules compile in parallel, and two
-- that failed together printed word by word over each other (geng-lang
-- @releasing.md@ §RL18.5).
{-# NOINLINE depErrorLock #-}
depErrorLock :: MVar ()
depErrorLock =
  unsafePerformIO (newMVar ())

getInterface :: Result -> Maybe I.Interface
getInterface result =
  case result of
    RLocal iface _ _ -> Just iface
    RForeign iface -> Just iface
    RKernelLocal _ -> Nothing
    RKernelForeign -> Nothing

-- MAKE DOCS

data DocsStatus
  = DocsNeeded
  | DocsNotNeeded

makeDocs :: DocsStatus -> Can.Module -> Maybe Docs.Module
makeDocs status modul =
  case status of
    -- A dependency's documentation is for reading, so it is never refused
    -- (geng-lang @geng-doc.md@ §DC15.3): a module missing a comment is
    -- documented without it. Publishing checks a package's own ('Build').
    DocsNeeded ->
      Just (Docs.fromModuleLenient modul)
    DocsNotNeeded ->
      Nothing

-- BINARY

-- | @d.dat@'s. 'Details' has none, on purpose — see its own comment.
instance Binary Header where
  put (Header a b c d) = put a >> put b >> put c >> put d
  get =
    do
      a <- get
      b <- get
      c <- get
      d <- get
      return (Header a b c d)

instance Binary ValidOutline where
  put outline =
    case outline of
      ValidApp a b -> putWord8 0 >> put a >> put b
      ValidPkg a b c d -> putWord8 1 >> put a >> put b >> put c >> putRule d

  get =
    do
      n <- getWord8
      case n of
        0 -> liftM2 ValidApp get get
        1 -> liftM4 ValidPkg get get get getRule
        _ -> fail "binary encoding of ValidOutline was corrupted"

instance Binary Local where
  put (Local a b c d e f g) = put a >> put b >> put c >> put d >> put e >> put f >> put g
  get =
    do
      a <- get
      b <- get
      c <- get
      d <- get
      e <- get
      f <- get
      g <- get
      return (Local a b c d e f g)

instance Binary Foreign where
  get = liftM2 Foreign get get
  put (Foreign a b) = put a >> put b

-- | One package's artifacts, in the shared cache (D101).
--
-- 'DepArtifacts' itself has no instance and does not need one: it used to have
-- one that dropped '_cores' on the way out and returned an empty map on the way
-- in, and 'Cached' is what a file holds now — @Data.Binary@ for the interfaces
-- and the kernel chunks, C10's wire format for the Core.
instance Binary Cached where
  put (Cached a b c d) = put a >> put b >> put c >> put d
  get = liftM4 Cached get get get get
