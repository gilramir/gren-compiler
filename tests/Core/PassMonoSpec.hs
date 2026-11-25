{-# LANGUAGE OverloadedStrings #-}

-- | Monomorphization by shape: a definition used at types that lay out
-- differently is a copy per shape, and no copy has a type variable
-- (geng-lang @m3-native.md@ §NA3, D491–D493; review-2026-11-21 §8.7).
module Core.PassMonoSpec where

import Core.AST qualified as Core
import Core.Pass.Mono qualified as Mono
import Data.List qualified as List
import Data.Map qualified as Map
import Data.Name (Name)
import Data.Name qualified as Name
import Gren.ModuleName qualified as ModuleName
import Gren.Package qualified as Pkg
import Helpers.Core
import Test.Hspec

spec :: Spec
spec = do
  describe "the copies" $ do
    it "one per shape, named by it" $
      let out = mono [user "f" intT, user "g" stringT, user "h" floatT]
       in do
            copiesOf "id" out `shouldBe` ["id$kF8", "id$kI4", "id$kP"]
            render (bodyOf "f" out) `shouldBe` "id$kI4(x)"
            render (bodyOf "g" out) `shouldBe` "id$kP(x)"
            render (bodyOf "h" out) `shouldBe` "id$kF8(x)"

    it "one for two pointer types" $
      let out = mono [user "g" stringT, user "a" arrayT]
       in do
            copiesOf "id" out `shouldBe` ["id$kP"]
            render (bodyOf "a" out) `shouldBe` "id$kP(x)"

    it "none for a definition nothing uses" $
      copiesOf "id" (mono []) `shouldBe` []

  describe "what it holds" $ do
    it "no type variable in any copy" $
      let out = mono [user "f" intT, user "g" stringT]
       in [n | Core.Bind b v <- Core._moduleDefs out, n <- [Core._binderName b], n /= "id", hasVar v]
            `shouldBe` []

    it "a closed definition keeps its name" $
      let out = mono [user "f" intT]
       in List.sort [Core._binderName b | Core.Bind b _ <- Core._moduleDefs out] `shouldBe` ["f", "id", "id$kI4"]

-- RUNNING THE PASS

mono :: [Core.Bind] -> Core.Module
mono defs = Mono.run Core.ExternC False (program (identity : defs)) Map.! home

copiesOf :: Name -> Core.Module -> [Name]
copiesOf base m =
  List.sort
    [ n
    | Core.Bind b _ <- Core._moduleDefs m,
      let n = Core._binderName b,
      n /= base,
      takeWhile (/= '$') (Name.toChars n) == Name.toChars base
    ]

hasVar :: Core.Expr -> Bool
hasVar e = typeHasVar (Core.typeOf e) || any hasVar (children e)

typeHasVar :: Core.Type -> Bool
typeHasVar t =
  case t of
    Core.TVar _ -> True
    Core.TCon _ args -> any typeHasVar args
    Core.TFun args r -> any typeHasVar (r : args)
    Core.TRecord fields _ -> any (typeHasVar . snd) fields
    Core.TForall _ _ body -> typeHasVar body

-- THE PROGRAM

aT :: Core.Type
aT = Core.TVar "a"

-- | @id : a -> a@.
identity :: Core.Bind
identity =
  let t = Core.TFun [aT] aT
   in Core.Bind (Core.Binder "id" t span0) (Core.Expr (Core.ELam [Core.Binder "k" aT span0] (Core.Expr (Core.EVar "k") aT span0)) t span0)

-- | @name x = id x@ at one type.
user :: Name -> Core.Type -> Core.Bind
user name t =
  let fnT = Core.TFun [t] t
      useId = Core.Expr (Core.EGlobal (Core.QualName home "id")) fnT span0
   in Core.Bind (Core.Binder name fnT span0) (Core.Expr (Core.ELam [Core.Binder "x" t span0] (Core.Expr (Core.EApp useId [Core.Expr (Core.EVar "x") t span0]) t span0)) fnT span0)

stringT :: Core.Type
stringT = Core.TCon (Core.QualName ModuleName.string "String") []

floatT :: Core.Type
floatT = Core.TCon (Core.QualName (ModuleName.Canonical Pkg.core "Basics") "Float") []

arrayT :: Core.Type
arrayT = Core.TCon (Core.QualName ModuleName.array "Array") [intT]
