{-# LANGUAGE OverloadedStrings #-}

-- | Small functions inlined and the cases that leaves known folded
-- (geng-lang @m2-beam-toptier.md@ §TT11, D442, D545, D792;
-- review-2026-11-21 §8.7).
module Core.PassInlineSpec where

import Core.AST qualified as Core
import Core.Pass.Inline qualified as Inline
import Core.Prim qualified as Prim
import Data.Map qualified as Map
import Data.Name (Name)
import Helpers.Core
import Test.Hspec

spec :: Spec
spec = do
  describe "what it inlines" $ do
    it "a small function, its argument a variable" $
      inline [idK] (call (globalE "id") [var "n"]) `shouldBe` "n"

    it "binds an argument that is not a value where the call was, in order" $
      inline [addK, pureG] (call (globalE "add") [call (globalE "g") [var "n"], call (globalE "g") [one]])
        `shouldBe` "let $n0 = g(n) in let $n1 = g(1) in prim($n0, $n1)"

    it "a function @inline marks, whatever its size" $
      inline' [big] ["big"] (call (globalE "big") [var "n"]) `shouldNotBe` "big(n)"

  describe "what it folds" $ do
    it "a case of a known literal to its branch" $
      inline [pick] (call (globalE "pick") [one]) `shouldBe` "10"

    it "Int arithmetic of literals to its answer" $
      inline [addK] (call (globalE "add") [int 2, int 3]) `shouldBe` "5"

  describe "what it leaves" $ do
    it "a call to a recursive function" $
      inline [loopK] (call (globalE "loop") [var "n"]) `shouldBe` "loop(n)"

    it "a body past the size limit" $
      inline [big] (call (globalE "big") [var "n"]) `shouldBe` "big(n)"

    it "a body that logs" $
      inline [logs] (call (globalE "logs") [var "n"]) `shouldBe` "logs(n)"

    it "on JavaScript, a call no case matches (D792)" $
      inlineMatched [idK] (call (globalE "id") [var "n"]) `shouldBe` "id(n)"

-- RUNNING THE PASS

inline :: [Core.Bind] -> Core.Expr -> String
inline defs body = inline' defs [] body

-- | With the names that @\@inline@ marks.
inline' :: [Core.Bind] -> [Name] -> Core.Expr -> String
inline' defs marked body =
  let m = (modul (defs ++ [bind "f" (lam ["n"] body)])) {Core._moduleInline = [Core.QualName home q | q <- marked]}
   in render (bodyOf "f" (Inline.run (Map.singleton home m) Map.! home))

inlineMatched :: [Core.Bind] -> Core.Expr -> String
inlineMatched defs body =
  render (bodyOf "f" (Inline.runWith Inline.Matched (program (defs ++ [bind "f" (lam ["n"] body)])) Map.! home))

-- THE CANDIDATES

idK :: Core.Bind
idK = bind "id" (lam ["k"] (var "k"))

pureG :: Core.Bind
pureG = bind "g" (lam ["k"] (cases (var "k") [var "k", call (globalE "g") [var "k"]]))

addK :: Core.Bind
addK = bind "add" (lam ["a", "b"] (prim (Prim.IntOp Prim.I32 Prim.IAdd) [var "a", var "b"]))

pick :: Core.Bind
pick = bind "pick" (lam ["k"] (cases (var "k") [int 10, int 20]))

loopK :: Core.Bind
loopK = bind "loop" (lam ["k"] (cases (var "k") [var "k", call (globalE "loop") [var "k"]]))

logs :: Core.Bind
logs = bind "logs" (lam ["k"] (logged (var "k")))

-- | A body of thirty additions, past 'Inline.sizeLimit'.
big :: Core.Bind
big = bind "big" (lam ["k"] (foldr (\_ acc -> prim (Prim.IntOp Prim.I32 Prim.IAdd) [var "k", acc]) (var "k") [1 .. 30 :: Int]))
