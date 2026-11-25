{-# LANGUAGE OverloadedStrings #-}

-- | A binding one alternative reads moves into it, one nothing reads goes,
-- and nothing that writes, logs or may be written in place moves
-- (geng-lang @docs/m3-floatin.md@, D878–D884, §FI14; review-2026-11-21 §8.7).
module Core.PassFloatInSpec where

import Core.AST qualified as Core
import Core.Pass.FloatIn qualified as FloatIn
import Core.Prim qualified as Prim
import Data.Int (Int32)
import Data.Name (Name)
import Helpers.Core
import Test.Hspec

spec :: Spec
spec = do
  describe "where a binding goes" $ do
    it "into the one alternative that reads it" $
      placesOf "x" (floatIn [] (let_ [("x", g 1)] (cases (var "n") [var "x", one])))
        `shouldBe` [[0]]

    it "into a case under a let in the body" $
      placesOf "x" (floatIn [] (let_ [("x", g 1)] (let_ [("y", g 2)] (cases (var "n") [int 3, var "x"]))))
        `shouldBe` [[1]]

    it "nowhere, when nothing reads it" $
      placesOf "x" (floatIn [] (let_ [("x", g 1)] (cases (var "n") [one, int 2])))
        `shouldBe` []

  describe "where a binding stays" $ do
    it "read by two alternatives" $
      placesOf "x" (floatIn [] (let_ [("x", g 1)] (cases (var "n") [var "x", var "x"])))
        `shouldBe` [[]]

    it "read by the scrutinee" $
      placesOf "x" (floatIn [] (let_ [("x", g 1)] (cases (var "x") [one, int 2])))
        `shouldBe` [[]]

    it "read only under a lambda, which could run it again" $
      placesOf "x" (floatIn [] (let_ [("x", g 1)] (lam ["k"] (var "x"))))
        `shouldBe` [[]]

    it "logging, even unread (C2)" $
      placesOf "x" (floatIn [] (let_ [("x", logged one)] (cases (var "n") [one, int 2])))
        `shouldBe` [[]]

    it "calling a global that logs" $
      placesOf "x" (floatIn [bind "g" (lam ["k"] (logged (var "k")))] (let_ [("x", g 1)] (cases (var "n") [var "x", one])))
        `shouldBe` [[]]

  -- §FI14, P1: reading d, then handing d to a write in place, keeps the
  -- read where it was; the same shape with a pure call moves it.
  describe "a read before a write in place" $ do
    it "stays before the write" $
      let body = let_ [("x", call (globalE "get") [var "n"]), ("y", call (globalE "wrap") [one, var "n"])] (cases (var "y") [var "x", one])
       in placesOf "x" (floatIn writers body) `shouldBe` [[]]

    it "moves when the later call writes nothing" $
      let body = let_ [("x", call (globalE "get") [var "n"]), ("y", call (globalE "get") [var "n"])] (cases (var "y") [var "x", one])
       in placesOf "x" (floatIn writers body) `shouldBe` [[0]]

-- RUNNING THE PASS

-- | The pass over @f n = body@, beside other definitions (a pure @g@ by
-- default), answering @f@'s body.
floatIn :: [Core.Bind] -> Core.Expr -> Core.Expr
floatIn others body =
  let defs = others ++ [bind "g" (lam ["k"] (var "k")) | not (any ((== "g") . nameOf) others)] ++ [bind "f" (lam ["n"] body)]
      p = FloatIn.program (program defs)
   in bodyOf "f" (FloatIn.run p (modul defs))
  where
    nameOf = Core._binderName . Core._bindBinder

g :: Int32 -> Core.Expr
g k = call (globalE "g") [int k]

-- | A writer in place, as Core.Writes finds one, and a reader.
writers :: [Core.Bind]
writers =
  [ bind "edit" (lam ["o", "d"] (prim (Prim.DictOp Prim.DictEdit) [var "o", var "d", one, one, one])),
    bind "wrap" (lam ["o", "d"] (call (globalE "edit") [var "o", var "d"])),
    bind "get" (lam ["d"] (var "d"))
  ]

-- | Where each @let@ binding of a name is, as the alternatives on the way to
-- it: @[[]]@ where it was, @[[0]]@ in the first alternative, @[]@ gone.
placesOf :: Name -> Core.Expr -> [[Int]]
placesOf x e =
  case Core._exprValue e of
    Core.ELet binds body ->
      [[] | b <- binds, Core._binderName (Core._bindBinder b) == x]
        ++ concatMap (placesOf x . Core._bindValue) binds
        ++ placesOf x body
    Core.ECase scrut alts fallback ->
      placesOf x scrut
        ++ concat [map (i :) (placesOf x (Core._altBody a)) | (i, a) <- zip [0 ..] alts]
        ++ maybe [] (placesOf x) fallback
    _ -> concatMap (placesOf x) (children e)
