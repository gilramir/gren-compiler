{-# LANGUAGE OverloadedStrings #-}

-- | An @Array@ a loop only grows or writes is grown through a transient
-- (geng-lang D656, D697, D713, Dgmk34, D976; review-2026-11-21 §8.7).
module Core.PassArrayTransientSpec where

import Core.AST qualified as Core
import Core.Pass.ArrayTransient qualified as ArrayTransient
import Core.Prim qualified as Prim
import Data.List qualified as List
import Data.Map qualified as Map
import Data.Name (Name)
import Gren.ModuleName qualified as ModuleName
import Helpers.Core
import Test.Hspec

spec :: Spec
spec = do
  describe "arraytr, every loop that grows its array" $ do
    it "a loop that pushes, entered through a transient" $
      let out = pass False (\i acc -> loopCall i (push i acc))
       in do
            names out `shouldBe` ["rec", "rec$at"]
            arrayCalls (defOf "rec$at" out) `shouldBe` []
            transientOps (defOf "rec$at" out) `shouldSatisfy` (not . null)
            transientOps (defOf "rec" out) `shouldSatisfy` (not . null)

    it "leaves a loop that hands its array to another function" $
      names (pass False (\i acc -> loopCall (call (globalE "keep") [acc]) (push i acc)))
        `shouldBe` ["rec"]

    it "leaves a loop that grows one version twice (D976)" $
      names (pass False (\i acc -> let_ [("a", push i acc)] (loopCall i (push i acc))))
        `shouldBe` ["rec"]

    it "leaves a loop that only reads its array" $
      names (pass False (\i acc -> loopCall (call (arrayGlobal "length" [arrayT] intT) [acc]) acc))
        `shouldBe` ["rec"]

  describe "arraypop, only what a slice leaves quadratic (D713)" $ do
    it "leaves a loop that only pushes" $
      names (pass True (\i acc -> loopCall i (push i acc)))
        `shouldBe` ["rec"]

    it "takes a loop that sets an element (Dgmk34)" $
      let out = pass True (\i acc -> loopCall i (setAt i acc))
       in do
            names out `shouldBe` ["rec", "rec$at"]
            arrayCalls (defOf "rec$at" out) `shouldBe` []

-- RUNNING THE PASS

pass :: Bool -> (Core.Expr -> Core.Expr -> Core.Expr) -> Core.Module
pass popsOnly step =
  ArrayTransient.run popsOnly (Map.singleton home (modul [recursive step, keep])) Map.! home

names :: Core.Module -> [Name]
names m = List.sort (filter (/= "keep") [Core._binderName b | Core.Bind b _ <- Core._moduleDefs m])

-- | The calls to @Array@'s functions left.
arrayCalls :: Core.Expr -> [Name]
arrayCalls e =
  let here = case Core._exprValue e of
        Core.EGlobal (Core.QualName m n) | m == ModuleName.array -> [n]
        _ -> []
   in here ++ concatMap arrayCalls (children e)

transientOps :: Core.Expr -> [Prim.TransientPrim]
transientOps e =
  let here = case Core._exprValue e of
        Core.EPrim (Prim.TransientOp op) _ -> [op]
        _ -> []
   in here ++ concatMap transientOps (children e)

-- BUILDING THE LOOP

arrayT :: Core.Type
arrayT = Core.TCon (Core.QualName ModuleName.array "Array") [intT]

arrayVar :: Name -> Core.Expr
arrayVar n = Core.Expr (Core.EVar n) arrayT span0

arrayGlobal :: Name -> [Core.Type] -> Core.Type -> Core.Expr
arrayGlobal n ts r = Core.Expr (Core.EGlobal (Core.QualName ModuleName.array n)) (Core.TFun ts r) span0

-- | @rec i acc = case i of 1 -> acc; _ -> step i acc@,
-- @rec : Int -> Array Int -> Array Int@.
recursive :: (Core.Expr -> Core.Expr -> Core.Expr) -> Core.Bind
recursive step =
  Core.Bind
    (Core.Binder "rec" recT span0)
    ( Core.Expr
        ( Core.ELam
            [binder "i", Core.Binder "acc" arrayT span0]
            (Core.Expr (Core.ECase (var "i") [Core.Alt (Core.PLit (Core.LInt 1)) (arrayVar "acc"), Core.Alt Core.PWild (step (var "i") (arrayVar "acc"))] Nothing) arrayT span0)
        )
        recT
        span0
    )

recT :: Core.Type
recT = Core.TFun [intT, arrayT] arrayT

loopCall :: Core.Expr -> Core.Expr -> Core.Expr
loopCall i acc = Core.Expr (Core.EApp (Core.Expr (Core.EGlobal (Core.QualName home "rec")) recT span0) [i, acc]) arrayT span0

push :: Core.Expr -> Core.Expr -> Core.Expr
push x acc = Core.Expr (Core.EApp (arrayGlobal "pushLast" [intT, arrayT] arrayT) [x, acc]) arrayT span0

setAt :: Core.Expr -> Core.Expr -> Core.Expr
setAt i acc = Core.Expr (Core.EApp (arrayGlobal "set" [intT, intT, arrayT] arrayT) [i, i, acc]) arrayT span0

-- | A function the loop may hand its array to, which may keep it.
keep :: Core.Bind
keep = bind "keep" (lam ["v"] one)
