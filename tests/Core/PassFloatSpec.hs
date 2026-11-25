{-# LANGUAGE OverloadedStrings #-}

-- | A @let@ in a @let@'s right-hand side or a scrutinee floats out before it
-- (geng-lang @docs/pre-m3-js.md@ §JS2, D483; review-2026-11-21 §8.7).
module Core.PassFloatSpec where

import Core.AST qualified as Core
import Core.Pass.Float qualified as Float
import Core.Pass.Inline qualified as Inline
import Core.Prim qualified as Prim
import Data.Map qualified as Map
import Helpers.Core
import Test.Hspec

spec :: Spec
spec = do
  describe "what it floats" $ do
    it "a let in a let's right-hand side, to before it, in order" $
      let body = let_ [("a", let_ [("b", call (globalE "g") [one])] (var "b"))] (var "a")
       in letNames (float body) `shouldBe` [["b", "a"]]

    it "a let in a scrutinee, to before the case" $
      let body = cases (let_ [("b", call (globalE "g") [one])] (var "b")) [one, int 2]
          out = float body
       in do
            letNames out `shouldBe` [["b"]]
            map isCase (bodies out) `shouldBe` [True]

    it "a recursive group as a group" $
      let group = letRec [bind "go" (lam ["k"] (call (var "go") [var "k"]))] (var "go")
          out = float (let_ [("a", group)] (var "a"))
       in letNames out `shouldBe` [["go"], ["a"]]

    it "a let nested twice, the inner one first" $
      let inner = let_ [("c", one)] (var "c")
          body = let_ [("a", let_ [("b", inner)] (var "b"))] (var "a")
       in letNames (float body) `shouldBe` [["c", "b", "a"]]

  describe "after the inliner, which makes the shape" $ do
    it "the arguments an inlined call binds, out of the let it is the value of" $
      let add = bind "add" (lam ["a", "b"] (prim (Prim.IntOp Prim.I32 Prim.IAdd) [var "a", var "b"]))
          g = bind "g" (lam ["k"] (cases (var "k") [var "k", call (globalE "g") [var "k"]]))
          f = bind "f" (lam ["n"] (let_ [("a", call (globalE "add") [call (globalE "g") [var "n"], one])] (var "a")))
          inlined = Inline.run (program [add, g, f]) Map.! home
       in do
            render (bodyOf "f" inlined) `shouldBe` "let a = let $n0 = g(n) in prim($n0, 1) in a"
            render (bodyOf "f" (Float.run inlined)) `shouldBe` "let $n0 = g(n); a = prim($n0, 1) in a"

  describe "what it leaves" $ do
    it "a name bound in two sibling scopes, which the later shadows" $
      let body =
            let_
              [ ("a", let_ [("b", one)] (var "b")),
                ("c", let_ [("b", int 2)] (var "b"))
              ]
              (var "a")
       in render (float body) `shouldBe` "let b = 1; a = b; b = 2; c = b in a"

    -- review-2026-11-21 §8.7: counted left-biased, @x@ was bound once here,
    -- since the first child's count hid the lambda's, and the inner @x@
    -- floated over the read of the lambda's. Bound twice on one path, it
    -- stays, and so, the count being the name's, does the sibling's.
    it "a name a lambda binds and reads, bound again in a let under it" $
      let under = lam ["x"] (let_ [("a", let_ [("x", int 2)] (var "x"))] (var "x"))
          body = let_ [("u", let_ [("x", one)] (var "x"))] under
       in render (float body) `shouldBe` "let u = let x = 1 in x in \\x -> let a = let x = 2 in x in x"

    it "a let under a lambda in the right-hand side" $
      let body = let_ [("f", lam ["k"] (let_ [("b", var "k")] (var "b")))] (var "f")
       in float body `shouldBe` body

    it "a let in a case alternative" $
      let body = cases (var "n") [let_ [("b", one)] (var "b"), int 2]
       in float body `shouldBe` body

-- RUNNING THE PASS

float :: Core.Expr -> Core.Expr
float body = bodyOf "f" (Float.run (modul [bind "f" (lam ["n"] body)]))

bodies :: Core.Expr -> [Core.Expr]
bodies e =
  case Core._exprValue e of
    Core.ELet _ body -> bodies body
    Core.ELetRec _ body -> bodies body
    _ -> [e]

isCase :: Core.Expr -> Bool
isCase e =
  case Core._exprValue e of
    Core.ECase {} -> True
    _ -> False
