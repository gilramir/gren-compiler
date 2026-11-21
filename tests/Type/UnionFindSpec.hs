module Type.UnionFindSpec where

import Control.Monad (replicateM_)
import Test.Hspec (Spec, describe, it, shouldReturn)
import Type.UnionFind qualified as UF

-- | A shared point's class stays shared through every union, whichever side
-- the union keeps as the representative (geng-lang @m4-compiler-ram.md@
-- §CR7, Dgmk41): "Type.Unify" reads it to keep a mismatch from making a
-- closed alias's one variable @Error@ for every mention of it.
spec :: Spec
spec =
  describe "shared points" $ do
    it "a fresh point is not shared" $ do
      p <- UF.fresh ()
      UF.isShared p `shouldReturn` False
    it "a shared point is" $ do
      p <- UF.freshShared ()
      UF.isShared p `shouldReturn` True
    it "two plain points stay plain when joined" $ do
      a <- UF.fresh ()
      b <- UF.fresh ()
      UF.union a b ()
      UF.isShared a `shouldReturn` False
      UF.isShared b `shouldReturn` False
    it "a plain point joined to a shared one is shared, the shared one heavier" $ do
      s <- UF.freshShared ()
      heavier s
      p <- UF.fresh ()
      UF.union p s ()
      UF.isShared p `shouldReturn` True
      UF.isShared s `shouldReturn` True
    it "a plain point joined to a shared one is shared, the plain one heavier" $ do
      p <- UF.fresh ()
      heavier p
      s <- UF.freshShared ()
      UF.union s p ()
      UF.isShared p `shouldReturn` True
      UF.isShared s `shouldReturn` True
    it "the flag is not counted as weight" $ do
      -- a shared point of weight 1 joined to a plain class of weight 3: the
      -- plain class stays the representative, as it would unflagged
      p <- UF.fresh ()
      heavier p
      s <- UF.freshShared ()
      UF.union s p ()
      pid <- UF.pointId p
      UF.pointId s `shouldReturn` pid
      UF.redundant s `shouldReturn` True
  where
    heavier point =
      replicateM_ 2 $ do
        q <- UF.fresh ()
        UF.union point q ()
