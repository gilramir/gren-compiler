{-# LANGUAGE OverloadedStrings #-}

module Json.DecodeSpec (spec) where

import Data.ByteString.Builder qualified as B
import Data.ByteString.Char8 qualified as BC
import Data.ByteString.Lazy.Char8 qualified as LBS
import Gren.Compiler.Type qualified as Type
import Json.Decode qualified as D
import Json.Encode qualified as E
import Test.Hspec (Spec, describe, it, shouldBe)

-- | A one-line JSON object whose @type@ string starts at the given column,
-- after a @pad@ string long enough to put it there.
placedAt :: Int -> BC.ByteString
placedAt column =
  let before = "{\"pad\":\"" :: String
      between = "\",\"type\":\"" :: String
      padding = column - 1 - length before - length between
   in BC.pack (before ++ replicate padding 'x' ++ between ++ "String.Parser.Parser Basics.Int\"}")

-- | The type read there, written back as JSON, or that it did not decode.
typeAt :: Int -> String
typeAt column =
  either
    (const "does not decode")
    (LBS.unpack . B.toLazyByteString . E.encodeUgly . Type.encode)
    (D.fromByteString (D.field "type" Type.decoder) (placedAt column))

spec :: Spec
spec = do
  describe "customString reads a string's contents as a text of their own (geng-lang geng-doc.md §DC16)" $ do
    it "decodes a type at the start of a line" $
      typeAt 20 `shouldBe` "\"String.Parser.Parser Basics.Int\""

    -- The parser's columns are 16 bits. A dependency's documentation is
    -- cached as one line of JSON, often longer than 65,535 characters, and a
    -- type string with a token at column 65,536 had it at column 0 once the
    -- column wrapped, where no token of a type may start, so the type did
    -- not parse; that hid all of `core`'s documentation from `geng doc`.
    -- Every start from 65,480 to 65,540 puts one of the type's tokens there.
    it "decodes the same type wherever it sits, across column 65,536 too" $
      filter (/= typeAt 20) (map typeAt [65480 .. 65540])
        `shouldBe` []
