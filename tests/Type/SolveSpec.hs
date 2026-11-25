{-# LANGUAGE OverloadedStrings #-}

module Type.SolveSpec where

import AST.Canonical qualified as Can
import Data.Map qualified as Map
import Data.Name qualified as Name
import Data.NonEmptyList qualified as NE
import Gren.ModuleName qualified as ModuleName
import Reporting.Annotation qualified as A
import Reporting.Error.Type qualified as E
import Test.Hspec
import Type.Solve qualified as Solve
import Type.Type (Constraint (..), Type (..))
import Type.Type qualified as T

-- | The solver, asked directly (review-2026-11-21 T10): constraints built by
-- hand, as `Type.Constrain` would build them for a few definitions, and what
-- it answers. The corpus asks it through whole programs; this asks it the
-- questions each of its parts is there for, one at a time: unification and
-- its mismatch, the occurs check, generalization at a `let`, a rigid
-- variable, D157's monomorphic literal (`classes.md` §0.3) and defaulting.
spec :: Spec
spec = do
  describe "Unification" $ do
    it "a definition equated to Int is an Int" $ do
      x <- T.mkFlexVar
      answer <- solve (define "n" x (CEqual here E.Number T.int (E.NoExpectation (VarN x))) CSaveTheEnvironment)
      fmap (Map.lookup "n") answer `shouldBe` Right (Just (Can.Forall Map.empty intC))

    it "Int against Float is a mismatch" $ do
      answer <- solve (CEqual here E.Number T.int (E.NoExpectation T.float))
      outcome answer `shouldBe` Left ["mismatch"]

  describe "The occurs check" $ do
    it "a variable equated to a function of itself is an infinite type" $ do
      x <- T.mkFlexVar
      y <- T.mkFlexVar
      answer <- solve (define "f" x (CEqual here E.Lambda (FunN (VarN x) (VarN y)) (E.NoExpectation (VarN x))) CSaveTheEnvironment)
      outcome answer `shouldBe` Left ["infinite"]

  describe "Generalization" $ do
    it "a let-bound identity is used at Int and at Float" $ do
      a <- T.mkFlexVar
      let identity = FunN (VarN a) (VarN a)
      answer <-
        solve
          ( defineAt "id" [a] identity CTrue $
              CAnd
                [ CLocal here "id" (E.NoExpectation (FunN T.int T.int)),
                  CLocal here "id" (E.NoExpectation (FunN T.float T.float)),
                  CSaveTheEnvironment
                ]
          )
      fmap (fmap shapeOf . Map.lookup "id") answer `shouldBe` Right (Just "a -> a")

    it "a rigid variable does not become Int" $ do
      a <- T.nameToRigid "a" []
      answer <- solve (CLet [a] [] (header "n" (VarN a)) (CEqual here E.Number T.int (E.NoExpectation (VarN a))) CSaveTheEnvironment)
      outcome answer `shouldBe` Left ["mismatch"]

  describe "A literal bound with no arguments (D157)" $ do
    it "generalized, it is used at Int and at Float" $ do
      x <- T.mkFlexNumber
      answer <- solve (define "n" x CTrue (usedAtIntAndFloat "n"))
      outcome answer `shouldBe` Right ()

    it "restricted, it is one type, so Int and Float disagree" $ do
      x <- T.mkFlexNumber
      answer <- solve (CRestrict (define "n" x CTrue (usedAtIntAndFloat "n")))
      outcome answer `shouldBe` Left ["mismatch"]

    it "restricted and used nowhere, it defaults to Int" $ do
      x <- T.mkFlexNumber
      answer <- solve (CRestrict (define "n" x CTrue CSaveTheEnvironment))
      fmap (Map.lookup "n") answer `shouldBe` Right (Just (Can.Forall Map.empty intC))

-- FIXTURES

-- | One definition: its type is the variable, `headerCon` what its body says
-- of it, and `body` the rest of the program, which sees it generalized.
define :: Name.Name -> T.Variable -> Constraint -> Constraint -> Constraint
define name var =
  defineAt name [var] (VarN var)

defineAt :: Name.Name -> [T.Variable] -> Type -> Constraint -> Constraint -> Constraint
defineAt name vars tipe headerCon body =
  CLet [] vars (header name tipe) headerCon body

header :: Name.Name -> Type -> Map.Map Name.Name (A.Located Type)
header name tipe =
  Map.singleton name (A.At here tipe)

usedAtIntAndFloat :: Name.Name -> Constraint
usedAtIntAndFloat name =
  CAnd
    [ CLocal here name (E.NoExpectation T.int),
      CLocal here name (E.NoExpectation T.float),
      CSaveTheEnvironment
    ]

solve :: Constraint -> IO (Either [String] (Map.Map Name.Name Can.Annotation))
solve constraint =
  do
    result <- Solve.run constraint
    return $
      case result of
        Right solved -> Right (Solve._annotations solved)
        Left errors -> Left (map kind (NE.toList errors))

outcome :: Either [String] a -> Either [String] ()
outcome =
  fmap (const ())

kind :: E.Error -> String
kind e =
  case e of
    E.BadExpr {} -> "mismatch"
    E.BadPattern {} -> "pattern"
    E.InfiniteType {} -> "infinite"

-- | Whether a function type is from one variable to the same one, since the
-- name the solver gives the variable is its own business.
shapeOf :: Can.Annotation -> String
shapeOf annotation =
  case annotation of
    Can.Forall _ (Can.TLambda (Can.TVar x) (Can.TVar y))
      | x == y -> "a -> a"
      | otherwise -> "a -> b"
    _ -> "another type"

intC :: Can.Type
intC =
  Can.TType ModuleName.basics "Int" []

here :: A.Region
here =
  A.Region (A.Position 1 1) (A.Position 1 2)
