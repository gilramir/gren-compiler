{-# LANGUAGE OverloadedStrings #-}

-- | A loop that keeps no old version of its @Dict@ calls the update's twin
-- with an owner of its own (geng-lang @m3-fold.md@ §FL10, D579, D582;
-- review-2026-11-21 §8.7).
module Core.PassTransientSpec where

import Core.AST qualified as Core
import Core.Pass.Transient qualified as Transient
import Core.Prim qualified as Prim
import Data.List qualified as List
import Data.Map qualified as Map
import Data.Name (Name)
import Gren.ModuleName qualified as ModuleName
import Helpers.Core
import Test.Hspec

spec :: Spec
spec = do
  describe "a loop it takes" $ do
    it "enters a copy with a fresh owner" $
      let out = transient (fill (\i d -> loopCall i (set i d)))
       in do
            names out `shouldBe` ["fill", "fill$tr"]
            entryCall (defOf "fill" out) `shouldBe` Just ("fill$tr", True)

    it "calls the twin, with the owner first" $
      let out = transient (fill (\i d -> loopCall i (set i d)))
       in globalsCalled (defOf "fill$tr" out) `shouldBe` [("fill$tr", "$owner"), ("setT$s1", "$owner")]

    it "a version read before it is handed to the update" $
      let out = transient (fill (\i d -> let_ [("x", get i d)] (loopCall (local "x") (set i d))))
       in names out `shouldBe` ["fill", "fill$tr"]

  describe "a loop it leaves" $ do
    it "reading the old version after the update" $
      let body i d = let_ [("e", set i d)] (let_ [("x", get i d)] (loopCall (local "x") (local "e")))
       in names (transient (fill body)) `shouldBe` ["fill"]

    it "handing the version to another function" $
      let body i d = loopCall (call (globalE "keep") [d]) (set i d)
       in names (transient (fill body)) `shouldBe` ["fill"]

    it "updating it twice on one path" $
      let body i d = let_ [("e", set i d)] (loopCall i (set i d))
       in names (transient (fill body)) `shouldBe` ["fill"]

    it "when core has no twin for the update" $
      let out = Transient.run (Map.fromList [(home, modul (fill (\i d -> loopCall i (set i d)) ++ [keep])), (ModuleName.dict, dictModule False)])
       in names (out Map.! home) `shouldBe` ["fill"]

-- RUNNING THE PASS

transient :: [Core.Bind] -> Core.Module
transient defs =
  Transient.run (Map.fromList [(home, modul (defs ++ [keep])), (ModuleName.dict, dictModule True)]) Map.! home

-- | The definitions other than @keep@, sorted: the pass orders them by
-- what calls what.
names :: Core.Module -> [Name]
names m = List.sort (filter (/= "keep") [Core._binderName b | Core.Bind b _ <- Core._moduleDefs m])

-- | The global an entry calls, and whether its first argument is a fresh
-- owner.
entryCall :: Core.Expr -> Maybe (Name, Bool)
entryCall e =
  case Core._exprValue e of
    Core.ELam _ (Core.Expr (Core.EApp (Core.Expr (Core.EGlobal q) _ _) (o : _)) _ _) ->
      Just (Core._qnName q, isOwner o)
    _ -> Nothing
  where
    isOwner o = case Core._exprValue o of
      Core.EPrim (Prim.DictOp Prim.DictOwner) _ -> True
      _ -> False

-- | Each global called with a variable first, and that variable.
globalsCalled :: Core.Expr -> [(Name, Name)]
globalsCalled e =
  let here = case Core._exprValue e of
        Core.EApp (Core.Expr (Core.EGlobal q) _ _) (Core.Expr (Core.EVar v) _ _ : _) -> [(Core._qnName q, v)]
        _ -> []
   in here ++ concatMap globalsCalled (children e)

-- BUILDING THE LOOP

dictT :: Core.Type
dictT = Core.TCon (Core.QualName ModuleName.dict "Dict") [intT, intT]

local :: Name -> Core.Expr
local n = node (Core.EVar n)

dictVar :: Name -> Core.Expr
dictVar n = Core.Expr (Core.EVar n) dictT span0

dictGlobal :: Name -> [Core.Type] -> Core.Type -> Core.Expr
dictGlobal n ts r = Core.Expr (Core.EGlobal (Core.QualName ModuleName.dict n)) (Core.TFun ts r) span0

-- | @fill i d = case i of 1 -> d; _ -> step i d@, @fill : Int -> Dict -> Dict@.
fill :: (Core.Expr -> Core.Expr -> Core.Expr) -> [Core.Bind]
fill step =
  [ Core.Bind
      (Core.Binder "fill" fillT span0)
      ( Core.Expr
          ( Core.ELam
              [binder "i", Core.Binder "d" dictT span0]
              (Core.Expr (Core.ECase (local "i") [Core.Alt (Core.PLit (Core.LInt 1)) (dictVar "d"), Core.Alt Core.PWild (step (local "i") (dictVar "d"))] Nothing) dictT span0)
          )
          fillT
          span0
      )
  ]

fillT :: Core.Type
fillT = Core.TFun [intT, dictT] dictT

loopCall :: Core.Expr -> Core.Expr -> Core.Expr
loopCall i d = Core.Expr (Core.EApp (Core.Expr (Core.EGlobal (Core.QualName home "fill")) fillT span0) [i, d]) dictT span0

set :: Core.Expr -> Core.Expr -> Core.Expr
set k d = Core.Expr (Core.EApp (dictGlobal "set$s1" [intT, intT, dictT] dictT) [k, k, d]) dictT span0

get :: Core.Expr -> Core.Expr -> Core.Expr
get k d = node (Core.EApp (dictGlobal "get$s1" [intT, dictT] intT) [k, d])

-- | A function the loop may hand its version to, which may keep it.
keep :: Core.Bind
keep = bind "keep" (lam ["v"] one)

-- | @core@'s @Dict@ as the specializer leaves it: copies of @set@ and @get@,
-- and @set@'s twin when asked for.
dictModule :: Bool -> Core.Module
dictModule withTwin =
  let fn n ps r = Core.Bind (Core.Binder n (Core.TFun (map snd ps) r) span0) (Core.Expr (Core.ELam [Core.Binder p t span0 | (p, t) <- ps] (Core.Expr (Core.EVar (fst (last ps))) r span0)) (Core.TFun (map snd ps) r) span0)
   in (modul ([fn "set$s1" [("k", intT), ("v", intT), ("d", dictT)] dictT, fn "get$s1" [("k", intT), ("d", dictT)] dictT] ++ [fn "setT$s1" [("o", intT), ("k", intT), ("v", intT), ("d", dictT)] dictT | withTwin]))
        { Core._moduleName = ModuleName.dict
        }
