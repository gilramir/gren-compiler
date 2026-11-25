{-# LANGUAGE OverloadedStrings #-}

-- | A fold copied for the function it is handed, so that the loop calls
-- nothing through a pointer (geng-lang @m3-fold.md@, D579, D581, D1058;
-- review-2026-11-21 §8.7).
module Core.PassFoldSpecSpec where

import Core.AST qualified as Core
import Core.Pass.FoldSpec qualified as FoldSpec
import Core.Prim qualified as Prim
import Data.List qualified as List
import Data.Map qualified as Map
import Data.Name (Name)
import Data.Name qualified as Name
import Gren.ModuleName qualified as ModuleName
import Helpers.Core
import Test.Hspec

spec :: Spec
spec = do
  describe "what it copies" $ do
    it "the loop for a lambda written at the call, the wrapper opened" $
      let out = foldSpec [user "f" adding]
       in do
            map base (copies out) `shouldBe` ["foldlHelp"]
            render (bodyOf "f" out) `shouldSatisfy` List.isInfixOf (Name.toChars (theCopy out) ++ "(")
            calledThroughParam (defOf (theCopy out) out) `shouldBe` False

    it "the loop for a global, which the copy calls by name" $
      let out = foldSpec [plus, user "f" (fnGlobal "plus")]
       in do
            map base (copies out) `shouldBe` ["foldlHelp"]
            render (defOf (theCopy out) out) `shouldSatisfy` List.isInfixOf "plus("

    it "one copy for one function twice in a module" $
      map base (copies (foldSpec [user "f" adding, user "g" adding])) `shouldBe` ["foldlHelp"]

    it "one copy per function" $
      map base (copies (foldSpec [plus, user "f" adding, user "g" (fnGlobal "plus")])) `shouldBe` ["foldlHelp", "foldlHelp"]

  describe "what it leaves" $ do
    it "a function the caller was handed" $
      let out = foldSpec [handedOn]
       in do
            copies out `shouldBe` []
            render (bodyOf "f" out) `shouldBe` "foldl(fn, n)"

-- RUNNING THE PASS

foldSpec :: [Core.Bind] -> Core.Module
foldSpec defs =
  FoldSpec.run (Map.fromList [(home, modul defs), (ModuleName.array, arrayModule)]) Map.! home

-- | The definitions the pass made, which are named by a counter.
copies :: Core.Module -> [Name]
copies m = List.sort [n | Core.Bind b _ <- Core._moduleDefs m, let n = Core._binderName b, '$' `elem` Name.toChars n]

-- | What a copy was made from.
base :: Name -> String
base = takeWhile (/= '$') . Name.toChars

-- | The one copy made.
theCopy :: Core.Module -> Name
theCopy m =
  case copies m of
    [c] -> c
    cs -> error ("not one copy: " ++ show cs)

-- | Whether the copy still applies its function parameter.
calledThroughParam :: Core.Expr -> Bool
calledThroughParam e =
  case Core._exprValue e of
    Core.EApp (Core.Expr (Core.EVar "fn") _ _) _ -> True
    _ -> any calledThroughParam (children e)

-- THE PROGRAM

stepT :: Core.Type
stepT = Core.TFun [intT, intT] intT

-- | @Array@ as @core@ has it, cut down: @foldlHelp@ counts @i@ down to 1,
-- folding @fn@ over it, and @foldl@ is the wrapper that starts it.
arrayModule :: Core.Module
arrayModule =
  let helpT = Core.TFun [stepT, intT, intT] intT
      foldlT = Core.TFun [stepT, intT] intT
      help = Core.Expr (Core.EGlobal (Core.QualName ModuleName.array "foldlHelp")) helpT span0
      fnV = Core.Expr (Core.EVar "fn") stepT span0
      helpBody =
        cases
          (var "i")
          [ var "acc",
            call help [fnV, call fnV [var "i", var "acc"], prim (Prim.IntOp Prim.I32 Prim.ISub) [var "i", one]]
          ]
   in ( modul
          [ Core.Bind (Core.Binder "foldlHelp" helpT span0) (Core.Expr (Core.ELam [Core.Binder "fn" stepT span0, binder "acc", binder "i"] helpBody) helpT span0),
            Core.Bind (Core.Binder "foldl" foldlT span0) (Core.Expr (Core.ELam [Core.Binder "fn" stepT span0, binder "acc"] (call help [fnV, var "acc", int 10])) foldlT span0)
          ]
      )
        { Core._moduleName = ModuleName.array
        }

-- | @name n = Array.foldl fn n@.
user :: Name -> Core.Expr -> Core.Bind
user name fn = bind name (lam ["n"] (call arrayFoldl [fn, var "n"]))

arrayFoldl :: Core.Expr
arrayFoldl = Core.Expr (Core.EGlobal (Core.QualName ModuleName.array "foldl")) (Core.TFun [stepT, intT] intT) span0

-- | @\\x d -> x + d@.
adding :: Core.Expr
adding = Core.Expr (Core.ELam [binder "x", binder "d"] (prim (Prim.IntOp Prim.I32 Prim.IAdd) [var "x", var "d"])) stepT span0

plus :: Core.Bind
plus = Core.Bind (Core.Binder "plus" stepT span0) adding

fnGlobal :: Name -> Core.Expr
fnGlobal n = Core.Expr (Core.EGlobal (Core.QualName home n)) stepT span0

-- | @f fn n = Array.foldl fn n@: the function is the caller's parameter.
handedOn :: Core.Bind
handedOn =
  let t = Core.TFun [stepT, intT] intT
   in Core.Bind
        (Core.Binder "f" t span0)
        (Core.Expr (Core.ELam [Core.Binder "fn" stepT span0, binder "n"] (call arrayFoldl [Core.Expr (Core.EVar "fn") stepT span0, var "n"])) t span0)
