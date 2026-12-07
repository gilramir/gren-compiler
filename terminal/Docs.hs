{-# LANGUAGE OverloadedStrings #-}

module Docs
  ( Flags (..),
    Output (..),
    run,
  )
where

import Build qualified
import Data.ByteString.Builder qualified as B
import Data.Map (Map)
import Data.NonEmptyList qualified as NE
import Generate qualified
import Gren.Details qualified as Details
import Gren.Docs qualified as Docs
import Gren.ModuleName qualified as ModuleName
import Data.Maybe qualified as Maybe
import Data.Map qualified as Map
import Gren.Outline (Outline)
import Gren.Outline qualified as Outline
import Gren.Version qualified as Version
import Json.Decode qualified as D
import Gren.Package qualified as Package
import Json.Encode qualified as Json
import Reporting qualified
import Reporting.Exit qualified as Exit
import Reporting.Task qualified as Task
import System.Directory qualified as Dir
import System.Environment qualified as Env
import System.FilePath ((</>))
import System.IO qualified as IO

-- FLAGS

data Flags = Flags
  { _output :: Maybe Output,
    _report :: Bool,
    _project_root :: FilePath,
    _outline :: Outline,
    _root_sources :: Build.Sources,
    _dependencies :: Map Package.Name Details.Dependency
  }

data Output
  = JSON FilePath
  | DevNull
  | DevStdOut
  | -- | What @geng doc@ reads: the project's documentation and every
    -- dependency's, as one JSON file (geng-lang @geng-doc.md@ §DC16).
    Lookup FilePath
  deriving (Show)

-- RUN

type Task a = Task.Task Exit.Docs a

run :: Flags -> IO ()
run flags@(Flags _ report _ _ _ _) =
  do
    style <- getStyle report
    Reporting.attemptWithStyle style Exit.docsToReport $
      runHelp style flags

-- | The documentation, with each exposed value's ownership facts (geng-lang
-- @m4-own.md@ §OW33, D970–D973), in two runs as a checked build is: the CLI's
-- first asks with @GENG_OWN_STAGE=dir@, and the package is built quietly and
-- staged for the ownership checker under @dir/new@ with every dependency's Core
-- ('Generate.packageOwnStage'), and nothing is written. The CLI checks it and
-- asks again with @GENG_OWN_FACTS@ naming a directory holding @new.tsv@, the
-- checker's @I@ lines, which this run gives the values before it writes them.
-- With neither, the binary run by itself, the documentation has no facts.
runHelp :: Reporting.Style -> Flags -> IO (Either Exit.Docs ())
runHelp style (Flags maybeOutput _ root outline sources dependencies) =
  Task.run $
    do
      details <- Task.eio Exit.DocsBadDetails (Details.load root outline dependencies)
      case maybeOutput of
        Just (Lookup target) -> lookupDocs target root outline sources dependencies details
        _ -> writeDocs style maybeOutput root sources details

writeDocs :: Reporting.Style -> Maybe Output -> FilePath -> Build.Sources -> Details.Details -> Task ()
writeDocs style maybeOutput root sources details =
    do
      exposed <- getExposed details
      stage <- Task.io (nonEmpty "GENG_OWN_STAGE")
      facts <- Task.io (nonEmpty "GENG_OWN_FACTS")
      case stage of
        Just dir ->
          do
            (_, cores) <- buildExposed Reporting.silent root details sources Build.KeepDocsAndCore exposed
            Task.io (Generate.packageOwnStage details cores (dir </> "new"))
        Nothing ->
          let build buildStyle =
                do
                  docs <- buildExposed buildStyle root details sources Build.KeepDocs exposed
                  Task.io (factsFrom facts details docs)
           in case maybeOutput of
                Just DevNull ->
                  do
                    _ <- build style
                    return ()
                Just DevStdOut ->
                  do
                    docs <- build Reporting.silent
                    let builder = Json.encodeUgly $ Docs.encode docs
                    Task.io $ B.hPutBuilder IO.stdout builder
                Nothing ->
                  build style >>= Task.io . Json.writeUgly "docs.json" . Docs.encode
                Just (JSON target) ->
                  build style >>= Task.io . Json.writeUgly target . Docs.encode
                Just (Lookup _) ->
                  return ()

-- | @geng doc@'s documentation: the project's own, if it is a package, made
-- as a reader reads it ('Build.KeepReadDocs', never refused), and each
-- dependency's from the shared cache ('Details.loadDocs'), with the targets
-- every module serves ('Docs.withTargets', from every package's Core). One
-- JSON, written to the file the front end names:
--
-- > {"project": PACKAGE or null, "packages": [PACKAGE, ...]}
-- > PACKAGE = {"name", "version", "summary", "modules": DOCS.JSON}
--
-- A dependency whose cached documentation does not decode is listed with a
-- @problem@ in place of its modules, and the rest are still read.
lookupDocs :: FilePath -> FilePath -> Outline.Outline -> Build.Sources -> Map Package.Name Details.Dependency -> Details.Details -> Task ()
lookupDocs target root outline sources dependencies details =
  do
    own <-
      case Details._outline details of
        Details.ValidPkg _ _ (m : ms) _ ->
          Just <$> buildExposed Reporting.silent root details sources Build.KeepReadDocs (NE.List m ms)
        _ ->
          return Nothing
    let cores = Details.loadCores details
        project =
          case (outline, own) of
            (Outline.Pkg pkg, Just docs) -> packageEntry pkg [("modules", Docs.encode docs)]
            _ -> Json.null
        dependency (pkg, bytes) =
          case (Map.lookup pkg dependencies, D.fromByteString Docs.decoder bytes) of
            (Just (Details.Dependency (Outline.Pkg o) _ _), Right docs) ->
              Just (packageEntry o [("modules", Docs.encode (Docs.withTargets pkg cores docs))])
            (Just (Details.Dependency (Outline.Pkg o) _ _), Left problem) ->
              Just (packageEntry o [("problem", Json.chars (decodeProblem problem))])
            _ ->
              Nothing
        value =
          Json.object
            [ "project" Json.==> project,
              "packages" Json.==> Json.list id (Maybe.mapMaybe dependency (Map.toList (Details.loadDocs details)))
            ]
    Task.io (Json.writeUgly target value)
  where
    decodeProblem problem =
      case problem of
        D.ParseProblem _ _ -> "its cached documentation is not JSON"
        D.DecodeProblem _ _ -> "its cached documentation is not in the form docs.json has"

    packageEntry o rest =
      Json.object $
        [ "name" Json.==> Package.encode (Outline._pkg_name o),
          "version" Json.==> Version.encode (Outline._pkg_version o),
          "summary" Json.==> Json.string (Outline._pkg_summary o)
        ]
          ++ [k Json.==> v | (k, v) <- rest]

nonEmpty :: String -> IO (Maybe String)
nonEmpty name =
  do
    value <- Env.lookupEnv name
    return $ case value of
      Just v | v /= "" -> Just v
      _ -> Nothing

factsFrom :: Maybe FilePath -> Details.Details -> Docs.Documentation -> IO Docs.Documentation
factsFrom facts details docs =
  case (facts, Details._outline details) of
    (Just dir, Details.ValidPkg _ pkg _ _) ->
      do
        let path = dir </> "new.tsv"
        present <- Dir.doesFileExist path
        if present
          then (\text -> Docs.withFacts (Package.toChars pkg) (lines text) docs) <$> readFile path
          else return docs
    _ ->
      return docs

-- GET INFORMATION

getStyle :: Bool -> IO Reporting.Style
getStyle report =
  if report then return Reporting.json else Reporting.terminal

getExposed :: Details.Details -> Task (NE.List ModuleName.Raw)
getExposed (Details.Details _ validOutline _ _ _ _ _) =
  case validOutline of
    Details.ValidApp _ _ ->
      Task.throw Exit.DocsApplication
    Details.ValidPkg _ _ exposed _ ->
      case exposed of
        [] -> Task.throw Exit.DocsNoExposed
        m : ms -> return (NE.List m ms)

-- BUILD PROJECTS

buildExposed :: Reporting.Style -> FilePath -> Details.Details -> Build.Sources -> Build.DocsGoal a -> NE.List ModuleName.Raw -> Task a
buildExposed style root details sources docsGoal exposed =
  Task.eio Exit.DocsBadBuild $
    Build.fromExposed style root details sources docsGoal exposed
