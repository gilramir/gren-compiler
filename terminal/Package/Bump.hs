{-# LANGUAGE OverloadedStrings #-}
{-# OPTIONS_GHC -Wno-x-partial #-}

module Package.Bump
  ( run,
    Flags (..),
  )
where

import Build qualified
import Command qualified
import Core.AST qualified as Core
import Data.List qualified as List
import Data.Map (Map)
import Data.NonEmptyList qualified as NE
import Deps.Diff qualified as Diff
import Deps.Refinements qualified as Refinements
import Deps.Package qualified as Package
import Gren.Details qualified as Details
import Gren.Magnitude qualified as M
import Gren.ModuleName qualified as ModuleName
import Gren.Outline qualified as Outline
import Gren.Package qualified as Pkg
import Gren.Version qualified as V
import Nitpick.Debug qualified as Nitpick
import Reporting qualified
import Reporting.Doc ((<+>))
import Reporting.Doc qualified as D
import Reporting.Exit qualified as Exit
import Reporting.Exit.Help qualified as Help
import Reporting.Task qualified as Task

-- RUN

data Flags = Flags
  { _interactive :: Bool,
    _project_path :: String,
    _known_versions :: [V.Version],
    _current_version :: Command.ProjectInfo,
    _published_version :: Command.ProjectInfo
  }
  deriving (Show)

run :: Flags -> IO ()
run flags@(Flags _ _ _ currentVersion publishedVersion) =
  Reporting.attempt Exit.bumpToReport $
    case (Command._project_outline currentVersion, Command._project_outline publishedVersion) of
      (Outline.Pkg currentPackage, Outline.Pkg publishedPkg) ->
        Task.run (bump flags currentPackage publishedPkg)
      _ ->
        error "Received outlines are in the wrong format"

-- BUMP

bump :: Flags -> Outline.PkgOutline -> Outline.PkgOutline -> Task.Task Exit.Bump ()
bump flags@(Flags _ _ knownVersions _ _) currentOutline@(Outline.PkgOutline _ _ _ vsn _ _ _ _ _) publishedOutline =
  Task.eio id $
    case reverse knownVersions of
      (v : vs) ->
        let bumpableVersions =
              map (\(old, _, _) -> old) (Package.bumpPossibilities (v, vs))
         in if elem vsn bumpableVersions
              then Task.run $ suggestVersion flags currentOutline publishedOutline
              else do
                return $
                  Left $
                    Exit.BumpUnexpectedVersion vsn $
                      map head (List.group (List.sort bumpableVersions))
      [] ->
        error "known versions was empty"

-- SUGGEST VERSION

suggestVersion :: Flags -> Outline.PkgOutline -> Outline.PkgOutline -> Task.Task Exit.Bump ()
suggestVersion flags@(Flags _ root _ (Command.ProjectInfo _ currentSources currentDeps) (Command.ProjectInfo _ publishedSources publishedDeps)) currentOutline@(Outline.PkgOutline _ _ _ vsn _ _ _ _ _) publishedOutline =
  do
    new <- generateDocs root currentOutline currentSources currentDeps
    -- The version about to be tagged may not call @Debug@ (geng-lang
    -- Dnene102); the published one is not asked, it is already out.
    case [ModuleName._module (Core._moduleName core) | core <- versionCores new, Nitpick.hasDebugUses core] of
      [] -> return ()
      m : ms -> Task.throw (Exit.BumpDebugUses m ms)
    old <- generateDocs root publishedOutline publishedSources publishedDeps
    outcome <- Task.io $ Refinements.decide True old new
    case outcome of
      Refinements.Stopped ->
        return ()
      Refinements.Decided verdicts oldDocs newDocs ->
        suggest flags root vsn (Diff.diff verdicts oldDocs newDocs)

suggest :: Flags -> FilePath -> V.Version -> Diff.PackageChanges -> Task.Task Exit.Bump ()
suggest flags root vsn changes =
  do
    let newVersion = Diff.bump changes vsn
    Task.io $
      changeVersion flags root newVersion $
        let old = D.fromVersion vsn
            new = D.fromVersion newVersion
            mag = D.fromChars $ M.toChars (Diff.toMagnitude changes)
         in "Based on your new API, this should be a"
              <+> D.green mag
              <+> "change ("
              <> old
              <> " => "
              <> new
              <> ")\n"
              <> "Bail out of this command and run 'geng diff' for a full explanation.\n"
              <> "\n"
              <> "Should I perform the update ("
              <> old
              <> " => "
              <> new
              <> ") in geng.toml? [Y/n] "

generateDocs :: FilePath -> Outline.PkgOutline -> Build.Sources -> Map Pkg.Name Details.Dependency -> Task.Task Exit.Bump Refinements.Version
generateDocs root outline@(Outline.PkgOutline _ _ _ _ exposed _ _ _ _) sources solution =
  do
    details <-
      Task.eio Exit.BumpBadDetails $
        Details.load root (Outline.Pkg outline) solution

    case Outline.flattenExposed exposed of
      [] ->
        Task.throw Exit.BumpNoExposed
      e : es ->
        (\(docs, cores) -> Refinements.Version docs cores details)
          <$> Task.eio Exit.BumpBadBuild (Build.fromExposed Reporting.silent root details sources Build.KeepDocsAndCore (NE.List e es))

versionCores :: Refinements.Version -> [Core.Module]
versionCores (Refinements.Version _ cores _) =
  cores

-- CHANGE VERSION

changeVersion :: Flags -> FilePath -> V.Version -> D.Doc -> IO ()
changeVersion flags root targetVersion question =
  do
    approved <- Reporting.ask (not $ _interactive flags) question
    if not approved
      then putStrLn "Okay, I did not change anything!"
      else do
        written <- Outline.writeVersion root targetVersion
        if written
          then
            Help.toStdout $
              "Version changed to "
                <> D.green (D.fromVersion targetVersion)
                <> "!\n"
          else
            Help.toStdout $
              "I could not find a version line in the [package] table of geng.toml, so I did not change it. Set it to "
                <> D.green (D.fromVersion targetVersion)
                <> " by hand.\n"
