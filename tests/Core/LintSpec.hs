{-# LANGUAGE OverloadedStrings #-}

-- | Core's well-formedness (geng-lang @docs/review-2026-11-21.md@ §8.5):
-- what `Core.Lint.check` holds a pass's Core to, each shown to pass when it
-- holds and to be found when it does not.
module Core.LintSpec where

import Core.AST qualified as Core
import Core.Lint qualified as Lint
import Data.Map qualified as Map
import Data.Name (Name)
import Gren.ModuleName qualified as ModuleName
import Gren.Package qualified as Pkg
import Test.Hspec

spec :: Spec
spec = do
  describe "well-formed Core" $ do
    it "has nothing to say of a function using its parameter" $
      lint [bind "f" (lam ["n"] (var "n"))] `shouldBe` []

    it "lets a let's binder be read in its body and a global be called" $
      lint
        [ bind "g" (lam ["n"] (var "n")),
          bind "f" (lam ["n"] (node (Core.ELet [bind "m" (var "n")] (call (globalE "g") [var "m"]))))
        ]
        `shouldBe` []

  describe "what it finds" $ do
    it "a variable no binder brings into scope" $
      lint [bind "f" (lam ["n"] (var "k"))] `shouldSatisfy` mentions "not in scope"

    it "a global the program binds nowhere" $
      lint [bind "f" (lam ["n"] (globalE "missing"))] `shouldSatisfy` mentions "bound nowhere"

    it "a binder shadowing one in scope" $
      lint [bind "f" (lam ["n"] (lam ["n"] (var "n")))] `shouldSatisfy` mentions "shadows"

    it "a top-level name bound twice" $
      lint [bind "f" one, bind "f" one] `shouldSatisfy` mentions "bound twice"

    it "a call past its function's parameters" $
      lint
        [ bind "g" (Core.Expr (Core.ELam [binder "a"] one) (Core.TFun [intT] intT) span0),
          bind "f" (lam ["n"] (call (Core.Expr (Core.EGlobal (Core.QualName home "g")) (Core.TFun [intT] intT) span0) [var "n", var "n"]))
        ]
        `shouldSatisfy` mentions "gives 2 argument(s) to a function of 1"

    it "lets a call short of its function's parameters be" $
      lint
        [ bind "g" (Core.Expr (Core.ELam [binder "a", binder "b"] one) (Core.TFun [intT, intT] intT) span0),
          bind "f" (lam ["n"] (call (Core.Expr (Core.EGlobal (Core.QualName home "g")) (Core.TFun [intT, intT] intT) span0) [var "n"]))
        ]
        `shouldBe` []

    it "a jump to no join" $
      lint [bind "f" (lam ["n"] (node (Core.EJump "nowhere" [])))] `shouldSatisfy` mentions "no join"

lint :: [Core.Bind] -> [String]
lint defs = Lint.check (Map.singleton home (modul defs))

mentions :: String -> [String] -> Bool
mentions needle found =
  any (contains needle) found
  where
    contains n hay = n `elem` [take (length n) (drop i hay) | i <- [0 .. length hay]]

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

one :: Core.Expr
one = node (Core.ELit (Core.LInt 1))

lam :: [Name] -> Core.Expr -> Core.Expr
lam names body = node (Core.ELam (map binder names) body)

call :: Core.Expr -> [Core.Expr] -> Core.Expr
call fn args = node (Core.EApp fn args)

bind :: Name -> Core.Expr -> Core.Bind
bind n value = Core.Bind (binder n) value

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
