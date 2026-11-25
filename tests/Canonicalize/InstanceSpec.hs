{-# LANGUAGE OverloadedStrings #-}

module Canonicalize.InstanceSpec where

import AST.Canonical qualified as Can
import Canonicalize.Instance qualified as Instance
import Data.Name qualified as Name
import Data.OneOrMore qualified as OneOrMore
import Gren.ModuleName qualified as ModuleName
import Reporting.Annotation qualified as A
import Reporting.Error.Canonicalize qualified as Error
import Reporting.Result qualified as Result
import Test.Hspec

-- | An instance head's arguments and its context (review-2026-11-21 T5,
-- geng-lang @m1b-classes.md@ §G56). Resolution picks an instance by the
-- head's constructor alone, so a head is for every value of its type: its
-- arguments are distinct variables. A context on a variable the head does not
-- have is refused before this, as CONSTRAINT ON NOTHING.
spec :: Spec
spec = do
  describe "An instance head's arguments" $ do
    it "distinct variables are the head's variables, in order" $
      heads [Can.TVar "k", Can.TVar "v"] `shouldBe` Right ["k", "v"]

    it "a concrete argument is refused: Eq (Box Int) would be chosen for Box String" $
      heads [Can.TType ModuleName.basics "Int" []] `shouldBe` Left "not a variable"

    it "a repeated variable is refused: Eq (Pair a a) would be chosen for Pair Int String" $
      heads [Can.TVar "a", Can.TVar "a"] `shouldBe` Left "repeats a"

    it "no arguments is a head with no variables" $
      heads [] `shouldBe` Right []

heads :: [Can.Type] -> Either String [Name.Name]
heads args =
  first (Instance.headVariables here "Eq" "Box" args)

first :: Result.Result () [()] Error.Error a -> Either String a
first result =
  case snd (Result.run result) of
    Right a -> Right a
    Left errors -> Left (OneOrMore.destruct (\e _ -> describeError e) errors)

describeError :: Error.Error -> String
describeError e =
  case e of
    Error.InstanceHeadArgumentNotVariable _ _ _ -> "not a variable"
    Error.InstanceHeadRepeatsVariable _ _ _ var -> "repeats " ++ Name.toChars var
    _ -> "another error"

here :: A.Region
here =
  A.Region (A.Position 1 1) (A.Position 1 2)
