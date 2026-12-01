{-# OPTIONS_GHC -Wall #-}

-- | What a build was made from, as a number.
--
-- __The artifact cache is keyed on content and not on time__ (D96), and this is
-- what "content" is. Stock keys its cache on the modification time of
-- @gren.json@ and on the modification time of each source file, because stock
-- reads those files itself and a time is the cheapest thing it has. This fork
-- does not read them: the frontend hands the builder every byte it will
-- compile — the project's sources and every dependency's — before the build
-- starts (@Gren.Details.Dependency@, @Build.Sources@). So the question "is this
-- the same source I compiled last time" can be asked of the bytes, which is
-- the same discipline C6 and C10 apply to the wire format: state the thing over
-- the content, never over a property the content happens to have had.
--
-- What that buys, in both directions:
--
--   * @touch@ing a file, or a @git checkout@ that restores it unchanged, does
--     not invalidate anything. A time-keyed cache recompiles.
--   * two edits inside one filesystem timestamp tick both invalidate. A
--     time-keyed cache misses the second, and the coarser the filesystem's
--     timestamps the wider that window is.
--
-- __This is a count and a SHA-256 chain__ (D97, and Dnene86 in geng-lang:
-- the security review's T3). It was a 64-bit FNV-1a, which defends the
-- ordinary case but not someone constructing a collision: a project could
-- serve a package's name and version from a @[sources]@ path with sources
-- tuned to the real release's fingerprint, a 2^32 birthday search, and leave
-- its own artifact in the shared cache for every later build of the real one.
-- Each run of bytes now replaces the digest with SHA-256 over the digest
-- before it, the run's length and the run, so two fingerprints agree only if
-- SHA-256 collides. A file name in the cache carries 128 bits of it
-- ('toName'), a 2^64 search.
module Gren.Fingerprint
  ( Fingerprint,
    empty,
    bytes,
    chars,
    word64,
    fingerprint,
    ofBytes,
    toHex,
    toName,
  )
where

import Crypto.Hash.SHA256 qualified as SHA256
import Data.Binary (Binary, get, put)
import Data.Bits (shiftR, (.&.))
import Data.ByteString qualified as BS
import Data.ByteString.UTF8 qualified as BS_UTF8
import Data.Word (Word64)
import Numeric qualified

-- | How many bytes went in, and the SHA-256 chain over them.
--
-- The count is not needed for the hash's strength any more, but it keeps the
-- cache's names readable by a person: how much went into a build.
data Fingerprint
  = Fingerprint !Word64 !BS.ByteString
  deriving (Eq, Ord, Show)

-- | Nothing fed in yet: no bytes, and a digest of 32 zero bytes.
empty :: Fingerprint
empty =
  Fingerprint 0 (BS.replicate 32 0)

-- | Feed a run of bytes, __length first__.
--
-- The length prefix is what makes the fold injective over a sequence of runs.
-- Without it a module named @Ab@ holding @c@ and one named @A@ holding @bc@
-- feed the same bytes in the same order, and a fingerprint of a whole
-- dependency set is exactly such a sequence — package names, module names and
-- sources, one after another. It is D94's length-prefixed sort key again, in a
-- different place and for the same reason.
bytes :: BS.ByteString -> Fingerprint -> Fingerprint
bytes bs (Fingerprint count digest) =
  let n = fromIntegral (BS.length bs)
   in Fingerprint (count + 8 + n) (SHA256.finalize (SHA256.updates SHA256.init [digest, le64 n, bs]))

-- | Feed text, as its UTF-8 bytes and length first. Module and package names
-- reach this as 'String's.
chars :: String -> Fingerprint -> Fingerprint
chars =
  bytes . BS_UTF8.fromString

-- | Feed a number, as eight bytes, least significant first.
word64 :: Word64 -> Fingerprint -> Fingerprint
word64 n (Fingerprint count digest) =
  Fingerprint (count + 8) (SHA256.finalize (SHA256.updates SHA256.init [digest, le64 n]))

-- | Feed another fingerprint, its count and its whole digest.
--
-- This is what makes a package's fingerprint cover its dependencies without
-- walking their sources again (D101): a package feeds in its own bytes and then
-- the fingerprints of the packages it was compiled against, so the number is a
-- Merkle hash over the part of the solution that can change its artifacts, and
-- nothing else.
fingerprint :: Fingerprint -> Fingerprint -> Fingerprint
fingerprint (Fingerprint otherCount otherDigest) fp =
  bytes otherDigest (word64 otherCount fp)

le64 :: Word64 -> BS.ByteString
le64 n =
  BS.pack [fromIntegral ((n `shiftR` (8 * i)) .&. 0xff) | i <- [0 .. 7 :: Int]]

-- | One run of bytes and nothing else.
ofBytes :: BS.ByteString -> Fingerprint
ofBytes bs =
  bytes bs empty

-- | The first 64 bits of the digest, as sixteen hex digits, for somewhere a
-- name is wanted rather than a comparison — 'Directories.artifactKey' is the
-- one caller, and it is hashing a string it made up rather than naming a
-- build artifact.
toHex :: Fingerprint -> String
toHex (Fingerprint _ digest) =
  hexOf (BS.take 8 digest)

hexOf :: BS.ByteString -> String
hexOf =
  concatMap (\w -> let h = Numeric.showHex w "" in replicate (2 - length h) '0' ++ h) . BS.unpack

-- | The whole fingerprint as a file name: the count and then 128 bits of the
-- digest.
--
-- A file name in the shared artifact cache is the /only/ thing that says
-- which sources an artifact was compiled from — there is no second check inside
-- the file — so it carries the count and enough of the digest that finding two
-- sources with one name is a 2^64 search.
toName :: Fingerprint -> String
toName (Fingerprint count digest) =
  let hex = Numeric.showHex count ""
   in replicate (16 - length hex) '0' ++ hex ++ "-" ++ hexOf (BS.take 16 digest)

instance Binary Fingerprint where
  put (Fingerprint a b) = put a >> put b
  get = Fingerprint <$> get <*> get
