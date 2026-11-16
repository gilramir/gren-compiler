{-# OPTIONS_GHC -Wall #-}

-- | The rules a @\@candidate@ is held to (geng-lang @m4-refine-wrap.md@
-- §WR11, Dgmk11): a function whose annotation's refinements the checker asks
-- without requiring them. A refuted one refuses nothing, so nothing may rely
-- on it: it is not exposed, and nothing names it, so it is never called and
-- its result's refinement is never assumed. And it asks something: its
-- annotation refines at least one name.
module Canonicalize.Candidate
  ( check,
  )
where

import AST.Canonical qualified as Can
import Canonicalize.NodeId qualified as NodeId
import Data.Maybe qualified as Maybe
import Data.Name qualified as Name
import Data.Set qualified as Set
import Gren.ModuleName qualified as ModuleName
import Reporting.Annotation qualified as A
import Reporting.Error.Canonicalize qualified as Error
import Reporting.Result qualified as Result

type Result i w a =
  Result.Result i w Error.Error a

-- | Every candidate the module declares, against its definition, the
-- module's exports, and every definition and instance method that could
-- name it.
check :: ModuleName.Canonical -> Can.Exports -> [A.Located Name.Name] -> Can.Decls -> [Can.Def] -> Result i w ()
check home exports candidates decls methods =
  do
    let named = Set.fromList (map A.toValue candidates)
    mapM_ (asksSomething named) (defs decls)
    mapM_ (\(A.At region name) -> if Can.isExposed exports name then Result.throw (Error.CandidateExposed region name) else Result.ok ()) candidates
    -- Most modules have none, and then nothing can use one.
    if Set.null named
      then Result.ok ()
      else mapM_ (unused home named) (concatMap NodeId.defExprs (defs decls ++ methods))

asksSomething :: Set.Set Name.Name -> Can.Def -> Result i w ()
asksSomething named def =
  case def of
    Can.TypedDef (A.At region name) _ _ _ _ refinements
      | Set.member name named,
        not (any (Maybe.isJust . Can._ref_predicate) refinements) ->
          Result.throw (Error.CandidateAsksNothing region name)
    _ ->
      Result.ok ()

unused :: ModuleName.Canonical -> Set.Set Name.Name -> Can.Expr -> Result i w ()
unused home named (Can.Expr _ region value) =
  case value of
    Can.VarTopLevel h name
      | h == home,
        Set.member name named ->
          Result.throw (Error.CandidateUsed region name)
    _ ->
      Result.ok ()

defs :: Can.Decls -> [Can.Def]
defs decls =
  case decls of
    Can.Declare def rest -> def : defs rest
    Can.DeclareRec def more rest -> def : more ++ defs rest
    Can.SaveTheEnvironment -> []
