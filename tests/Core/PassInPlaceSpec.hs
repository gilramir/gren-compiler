{-# LANGUAGE OverloadedStrings #-}

-- | An update of an affine record whose old record nothing reads again is
-- marked to write in place, and every other update copies (geng-lang
-- @m4-puritty.md@ §VA17, D984–D987; review-2026-11-21 §8.7).
module Core.PassInPlaceSpec where

import Core.AST qualified as Core
import Core.Pass.InPlace qualified as InPlace
import Data.Map qualified as Map
import Data.Name (Name)
import Helpers.Core
import Test.Hspec

spec :: Spec
spec = do
  describe "what it marks" $ do
    it "an update of an affine record built here and read no more" $
      writes [] (fresh (\r -> update r)) `shouldBe` [Core.InPlace]

    it "an update of a parameter every call hands a record of its own" $
      writes [] [step, caller] `shouldBe` [Core.InPlace]

  describe "what it copies" $ do
    it "an update whose old record is read after it" $
      writes [] (fresh (\r -> let_ [("s", update r)] (field r))) `shouldBe` [Core.Copy]

    it "an update of a record with nothing affine in it" $
      writes [] [bind "f" (lam ["n"] (let_ [("r", plainRecord)] (plainUpdate (recVar "r" plainT))))] `shouldBe` [Core.Copy]

    it "an update of a parameter of a function used as a value" $
      writes [] [step, caller, bind "g" (lam ["n"] (Core.Expr (Core.EGlobal (Core.QualName home "step")) stepT span0))] `shouldBe` [Core.Copy]

    it "an update of a parameter of a root, whose caller is unknown" $
      writes ["step"] [step, caller] `shouldBe` [Core.Copy]

-- RUNNING THE PASS

-- | Every update's mark, in order, after the pass, with the roots named.
writes :: [Name] -> [Core.Bind] -> [Core.Write]
writes roots defs =
  let m = (modul defs) {Core._moduleData = [tokenDecl]}
      out = InPlace.run [Core.QualName home r | r <- roots] (Map.singleton home m) Map.! home
   in concat [marks v | Core.Bind _ v <- Core._moduleDefs out]

marks :: Core.Expr -> [Core.Write]
marks e =
  let here = case Core._exprValue e of
        Core.EUpdate _ _ w -> [w]
        _ -> []
   in here ++ concatMap marks (children' e)
  where
    children' x = case Core._exprValue x of
      Core.EUpdate base fields _ -> base : map snd fields
      _ -> children x

-- THE PROGRAM

-- | @type Token = Token@, declared @affine@.
tokenT :: Core.Type
tokenT = Core.TCon (Core.QualName home "Token") []

tokenDecl :: Core.DataDecl
tokenDecl =
  Core.DataDecl
    { Core._dataName = Core.QualName home "Token",
      Core._dataParams = [],
      Core._dataTransparency = Core.Transparent,
      Core._dataCtors = [Core.Ctor (Core.QualName home "Token") 0 [] Nothing [] Nothing],
      Core._dataClasses = [],
      Core._dataAffine = True
    }

-- | @{ tok : Token, n : Int }@, affine for its token.
recT :: Core.Type
recT = Core.TRecord [("n", intT), ("tok", tokenT)] Nothing

plainT :: Core.Type
plainT = Core.TRecord [("n", intT)] Nothing

recVar :: Name -> Core.Type -> Core.Expr
recVar n t = Core.Expr (Core.EVar n) t span0

record :: Core.Expr
record = Core.Expr (Core.ERecord [("n", var "n"), ("tok", Core.Expr (Core.ECtor (Core.QualName home "Token") 0 []) tokenT span0)]) recT span0

plainRecord :: Core.Expr
plainRecord = Core.Expr (Core.ERecord [("n", var "n")]) plainT span0

update :: Core.Expr -> Core.Expr
update r = Core.Expr (Core.EUpdate r [("n", int 2)] Core.Copy) recT span0

plainUpdate :: Core.Expr -> Core.Expr
plainUpdate r = Core.Expr (Core.EUpdate r [("n", int 2)] Core.Copy) plainT span0

field :: Core.Expr -> Core.Expr
field r = node (Core.EAccess r "n")

-- | @f n = let r = { n = n, tok = Token } in body r@.
fresh :: (Core.Expr -> Core.Expr) -> [Core.Bind]
fresh body =
  [bind "f" (lam ["n"] (node (Core.ELet [Core.Bind (Core.Binder "r" recT span0) record] (body (recVar "r" recT)))))]

stepT :: Core.Type
stepT = Core.TFun [recT] recT

-- | @step r = { r | n = 2 }@.
step :: Core.Bind
step = Core.Bind (Core.Binder "step" stepT span0) (Core.Expr (Core.ELam [Core.Binder "r" recT span0] (update (recVar "r" recT))) stepT span0)

-- | @caller n = step { n = n, tok = Token }@.
caller :: Core.Bind
caller = bind "caller" (lam ["n"] (Core.Expr (Core.EApp (Core.Expr (Core.EGlobal (Core.QualName home "step")) stepT span0) [record]) recT span0))
