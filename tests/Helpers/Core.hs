{-# LANGUAGE OverloadedStrings #-}

-- | Core built by hand for the passes' specs (review-2026-11-21 §8.7): one
-- module, @Main@ in the application, every value an @Int@ unless a spec
-- gives a type, every span the same.
module Helpers.Core
  ( home,
    span0,
    intT,
    node,
    binder,
    var,
    globalE,
    int,
    one,
    lam,
    call,
    bind,
    let_,
    letRec,
    cases,
    prim,
    logged,
    modul,
    program,
    defOf,
    bodyOf,
    children,
    letNames,
    mentions,
    render,
  )
where

import Core.AST qualified as Core
import Core.Prim qualified as Prim
import Data.Int (Int32)
import Data.List qualified as List
import Data.Map (Map)
import Data.Map qualified as Map
import Data.Name (Name)
import Data.Name qualified as Name
import Gren.ModuleName qualified as ModuleName
import Gren.Package qualified as Pkg

home :: ModuleName.Canonical
home = ModuleName.Canonical Pkg.application "Main"

span0 :: Core.Span
span0 = Core.Span (Core.FileId 0) 1 1 1 1

intT :: Core.Type
intT = Core.TCon (Core.QualName (ModuleName.Canonical Pkg.core "Basics") "Int") []

node :: Core.Expr_ -> Core.Expr
node v = Core.Expr v intT span0

binder :: Name -> Core.Binder
binder n = Core.Binder n intT span0

var :: Name -> Core.Expr
var n = node (Core.EVar n)

globalE :: Name -> Core.Expr
globalE n = node (Core.EGlobal (Core.QualName home n))

int :: Int32 -> Core.Expr
int n = node (Core.ELit (Core.LInt n))

one :: Core.Expr
one = int 1

lam :: [Name] -> Core.Expr -> Core.Expr
lam names body = node (Core.ELam (map binder names) body)

call :: Core.Expr -> [Core.Expr] -> Core.Expr
call fn args = node (Core.EApp fn args)

bind :: Name -> Core.Expr -> Core.Bind
bind n value = Core.Bind (binder n) value

let_ :: [(Name, Core.Expr)] -> Core.Expr -> Core.Expr
let_ binds body = node (Core.ELet [bind n v | (n, v) <- binds] body)

letRec :: [Core.Bind] -> Core.Expr -> Core.Expr
letRec binds body = node (Core.ELetRec binds body)

-- | A case with the first alternative at 1 and the others the rest.
cases :: Core.Expr -> [Core.Expr] -> Core.Expr
cases scrut alts =
  node (Core.ECase scrut (zipWith Core.Alt (Core.PLit (Core.LInt 1) : repeat Core.PWild) alts) Nothing)

prim :: Prim.PrimOp -> [Core.Expr] -> Core.Expr
prim op args = node (Core.EPrim op args)

-- | @debug_log@ of a value, C2's barrier.
logged :: Core.Expr -> Core.Expr
logged e = prim Prim.DebugLog [e]

modul :: [Core.Bind] -> Core.Module
modul defs =
  Core.Module
    { Core._moduleName = home,
      Core._moduleFiles = Map.singleton (Core.FileId 0) home,
      Core._moduleData = [],
      Core._moduleClasses = [],
      Core._moduleInstances = [],
      Core._moduleDefs = defs,
      Core._moduleDefsRec = [],
      Core._moduleMain = Nothing,
      Core._moduleExports = [],
      Core._moduleExterns = [],
      Core._moduleInline = [],
      Core._moduleMeasures = [],
      Core._moduleAliases = [],
      Core._moduleSignatures = [],
      Core._moduleTyped = [],
      Core._moduleMeant = [],
      Core._moduleCandidates = []
    }

program :: [Core.Bind] -> Map ModuleName.Canonical Core.Module
program defs = Map.singleton home (modul defs)

-- | A top-level definition's value.
defOf :: Name -> Core.Module -> Core.Expr
defOf name m =
  case [v | Core.Bind b v <- Core._moduleDefs m, Core._binderName b == name] of
    v : _ -> v
    [] -> error ("no definition " ++ show name)

-- | A top-level function's body.
bodyOf :: Name -> Core.Module -> Core.Expr
bodyOf name m =
  case Core._exprValue (defOf name m) of
    Core.ELam _ body -> body
    _ -> error ("not a function: " ++ show name)

children :: Core.Expr -> [Core.Expr]
children e =
  case Core._exprValue e of
    Core.ELam _ body -> [body]
    Core.EApp fn args -> fn : args
    Core.ELet binds body -> map Core._bindValue binds ++ [body]
    Core.ELetRec binds body -> map Core._bindValue binds ++ [body]
    Core.EJoin binds body -> map Core._bindValue binds ++ [body]
    Core.EJump _ args -> args
    Core.ECase scrutinee alts fallback -> scrutinee : map Core._altBody alts ++ maybe [] pure fallback
    Core.ECtor _ _ args -> args
    Core.EPrim _ args -> args
    Core.ERecord fields -> map snd fields
    Core.EAccess e' _ -> [e']
    _ -> []

-- | The names each nested @let@ binds, outermost first, down a chain of
-- @let@ bodies.
letNames :: Core.Expr -> [[Name]]
letNames e =
  case Core._exprValue e of
    Core.ELet binds body -> map (Core._binderName . Core._bindBinder) binds : letNames body
    Core.ELetRec binds body -> map (Core._binderName . Core._bindBinder) binds : letNames body
    _ -> []

mentions :: String -> [String] -> Bool
mentions needle found =
  any (contains needle) found
  where
    contains n hay = n `elem` [take (length n) (drop i hay) | i <- [0 .. length hay]]

-- | An expression as a line of text, with no types or spans, for comparing
-- what a pass made: @g(n)@ a call, @let x = e; y = e' in b@,
-- @case s of 1 -> a | _ -> b@, @prim(…)@, @\\a b -> e@.
render :: Core.Expr -> String
render e =
  case Core._exprValue e of
    Core.EVar n -> Name.toChars n
    Core.EGlobal q -> Name.toChars (Core._qnName q)
    Core.ELit (Core.LInt n) -> show n
    Core.ELam bs body -> "\\" ++ unwords (map (Name.toChars . Core._binderName) bs) ++ " -> " ++ render body
    Core.EApp fn args -> render fn ++ "(" ++ List.intercalate ", " (map render args) ++ ")"
    Core.ELet binds body -> "let " ++ List.intercalate "; " (map renderBind binds) ++ " in " ++ render body
    Core.ELetRec binds body -> "letrec " ++ List.intercalate "; " (map renderBind binds) ++ " in " ++ render body
    Core.ECase scrut alts _ -> "case " ++ render scrut ++ " of " ++ List.intercalate " | " [renderPattern p ++ " -> " ++ render b | Core.Alt p b <- alts]
    Core.EPrim _ args -> "prim(" ++ List.intercalate ", " (map render args) ++ ")"
    Core.ECtor q _ args -> Name.toChars (Core._qnName q) ++ concatMap ((' ' :) . render) args
    _ -> "?"
  where
    renderBind (Core.Bind b v) = Name.toChars (Core._binderName b) ++ " = " ++ render v
    renderPattern p =
      case p of
        Core.PLit (Core.LInt n) -> show n
        Core.PVar b -> Name.toChars (Core._binderName b)
        Core.PCtor q _ _ -> Name.toChars (Core._qnName q)
        _ -> "_"
