{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE UnboxedTuples #-}
{-# OPTIONS_GHC -fno-warn-name-shadowing #-}

module Data.Name
  ( Name,
    --
    toChars,
    toGrenString,
    toBuilder,
    --
    fromPtr,
    fromChars,
    --
    getKernel,
    hasDot,
    splitDots,
    isKernel,
    isReservedModule,
    fromVarIndex,
    fromWords,
    fromManyNames,
    fromTypeVariable,
    fromTypeVariableScheme,
    sepBy,
    --
    int,
    int64,
    uint32,
    uint64,
    bigInt,
    int8,
    uint8,
    int16,
    uint16,
    float,
    float32,
    bool,
    eqClass,
    ordClass,
    order,
    inspectClass,
    inspectModule,
    inboundClass,
    inboundModule,
    inboundCheck,
    outboundClass,
    migrateClass,
    migrateModule,
    migrateCheck,
    outboundModule,
    outboundOut,
    char,
    string,
    num,
    integral,
    fractional,
    bits,
    appendable,
    bytes,
    maybe,
    result,
    array,
    dict,
    task,
    router,
    cmd,
    sub,
    portError,
    platform,
    virtualDom,
    debug,
    debugger,
    bitwise,
    basics,
    math,
    utils,
    negate,
    fromInt,
    fromFloat,
    true,
    false,
    value,
    node,
    program,
    _main,
    _Main,
    dollar,
    identity,
  )
where

import Control.Exception (assert)
import Data.Binary qualified as Binary
import Data.ByteString.Builder.Internal qualified as B
import Data.Coerce qualified as Coerce
import Data.List qualified as List
import Data.String qualified as Chars
import Data.Utf8 qualified as Utf8
import GHC.Exts
  ( Int (I#),
    Ptr,
    isTrue#,
  )
import GHC.Prim
import GHC.ST (ST (ST), runST)
import GHC.Word (Word8 (W8#))
import Gren.String qualified as ES
import Prelude hiding (length, maybe, negate)

-- NAME

type Name =
  Utf8.Utf8 GREN_NAME

data GREN_NAME

-- INSTANCES

instance Chars.IsString (Utf8.Utf8 GREN_NAME) where
  fromString = Utf8.fromChars

instance Binary.Binary (Utf8.Utf8 GREN_NAME) where
  get = Utf8.getUnder256
  put = Utf8.putUnder256

-- TO

toChars :: Name -> [Char]
toChars =
  Utf8.toChars

toGrenString :: Name -> ES.String
toGrenString =
  Coerce.coerce

toBuilder :: Name -> B.Builder
toBuilder =
  Utf8.toBuilder

-- FROM

fromPtr :: Ptr Word8 -> Ptr Word8 -> Name
fromPtr =
  Utf8.fromPtr

fromChars :: [Char] -> Name
fromChars =
  Utf8.fromChars

-- HAS DOT

hasDot :: Name -> Bool
hasDot name =
  Utf8.contains 0x2E {- . -} name

splitDots :: Name -> [Name]
splitDots name =
  Utf8.split 0x2E {- . -} name

-- GET KERNEL

getKernel :: Name -> Name
getKernel name@(Utf8.Utf8 ba#) =
  assert
    (isKernel name)
    ( runST
        ( let !size# = sizeofByteArray# ba# -# 12#
           in ST $ \s ->
                case newByteArray# size# s of
                  (# s, mba# #) ->
                    case copyByteArray# ba# 12# mba# 0# size# s of
                      s ->
                        case unsafeFreezeByteArray# mba# s of
                          (# s, ba# #) -> (# s, Utf8.Utf8 ba# #)
        )
    )

-- STARTS WITH

isKernel :: Name -> Bool
isKernel = Utf8.startsWith prefix_kernel

prefix_kernel :: Name
prefix_kernel = fromChars "Gren.Kernel."

-- | A module name under @Ext.@ or @Gren.Kernel.@: where an extern's
-- implementation files are named, so no Geng module may be (@m1b-extern.md@
-- §H15, Dnene101).
isReservedModule :: Name -> Bool
isReservedModule name =
  isKernel name || Utf8.startsWith prefix_ext name

prefix_ext :: Name
prefix_ext = fromChars "Ext."

-- FROM VAR INDEX

fromVarIndex :: Int -> Name
fromVarIndex n =
  runST
    ( do
        let !size = 2 + getIndexSize n
        mba <- newByteArray size
        writeWord8 mba 0 0x5F {- _ -}
        writeWord8 mba 1 0x76 {- v -}
        writeDigitsAtEnd mba size n
        freeze mba
    )

getIndexSize :: Int -> Int
getIndexSize n
  | n < 10 = 1
  | n < 100 = 2
  | True = ceiling (logBase 10 (fromIntegral n + 1) :: Float)

writeDigitsAtEnd :: MBA s -> Int -> Int -> ST s ()
writeDigitsAtEnd !mba !oldOffset !n =
  do
    let (q, r) = quotRem n 10
    let !newOffset = oldOffset - 1
    writeWord8 mba newOffset (0x30 + fromIntegral r)
    if q <= 0
      then return ()
      else writeDigitsAtEnd mba newOffset q

-- FROM TYPE VARIABLE

fromTypeVariable :: Name -> Int -> Name
fromTypeVariable name@(Utf8.Utf8 ba#) index =
  if index <= 0
    then name
    else
      let len# = sizeofByteArray# ba#
          end# = word8ToWord# (indexWord8Array# ba# (len# -# 1#))
       in if isTrue# (leWord# 0x30## end#) && isTrue# (leWord# end# 0x39##)
            then
              runST
                ( do
                    let !size = I# len# + 1 + getIndexSize index
                    mba <- newByteArray size
                    copyToMBA name mba
                    writeWord8 mba (I# len#) 0x5F {- _ -}
                    writeDigitsAtEnd mba size index
                    freeze mba
                )
            else
              runST
                ( do
                    let !size = I# len# + getIndexSize index
                    mba <- newByteArray size
                    copyToMBA name mba
                    writeDigitsAtEnd mba size index
                    freeze mba
                )

-- FROM TYPE VARIABLE SCHEME

fromTypeVariableScheme :: Int -> Name
fromTypeVariableScheme scheme =
  runST
    ( if scheme < 26
        then do
          mba <- newByteArray 1
          writeWord8 mba 0 (0x61 + fromIntegral scheme)
          freeze mba
        else do
          let (extra, letter) = quotRem scheme 26
          let !size = 1 + getIndexSize extra
          mba <- newByteArray size
          writeWord8 mba 0 (0x61 + fromIntegral letter)
          writeDigitsAtEnd mba size extra
          freeze mba
    )

-- FROM MANY NAMES
--
-- Creating a unique name by combining all the subnames can create names
-- longer than 256 bytes relatively easily. So instead, the first given name
-- (e.g. foo) is prefixed chars that are valid in JS but not Gren (e.g. _M$foo)
--
-- This should be a unique name since shadowing is dissallowed. It would not
-- be possible for multiple top-level cycles to include values with the same
-- name, so the important thing is to make the cycle name distinct from the
-- normal name. Same logic for destructuring patterns like (x,y)

fromManyNames :: [Name] -> Name
fromManyNames names =
  case names of
    [] ->
      blank
    -- NOTE: this case is needed for (let _ = Debug.log "x" x in ...)
    -- but maybe unused patterns should be stripped out instead

    Utf8.Utf8 ba# : _ ->
      let len# = sizeofByteArray# ba#
       in runST
            ( ST $ \s ->
                case newByteArray# (len# +# 3#) s of
                  (# s, mba# #) ->
                    case writeWord8Array# mba# 0# (wordToWord8# 0x5F## {-_-}) s of
                      s ->
                        case writeWord8Array# mba# 1# (wordToWord8# 0x4D## {-M-}) s of
                          s ->
                            case writeWord8Array# mba# 2# (wordToWord8# 0x24##) s of
                              s ->
                                case copyByteArray# ba# 0# mba# 3# len# s of
                                  s ->
                                    case unsafeFreezeByteArray# mba# s of
                                      (# s, ba# #) -> (# s, Utf8.Utf8 ba# #)
            )

blank :: Name
blank =
  fromWords [0x5F, 0x4D, 0x24 {-_M$-}]

-- FROM WORDS

fromWords :: [Word8] -> Name
fromWords words =
  runST
    ( do
        mba <- newByteArray (List.length words)
        writeWords mba 0 words
        freeze mba
    )

writeWords :: MBA s -> Int -> [Word8] -> ST s ()
writeWords !mba !i words =
  case words of
    [] ->
      return ()
    w : ws ->
      do
        writeWord8 mba i w
        writeWords mba (i + 1) ws

-- SEP BY

sepBy :: Word8 -> Name -> Name -> Name
sepBy (W8# sep#) (Utf8.Utf8 ba1#) (Utf8.Utf8 ba2#) =
  let !len1# = sizeofByteArray# ba1#
      !len2# = sizeofByteArray# ba2#
   in runST
        ( ST $ \s ->
            case newByteArray# (len1# +# len2# +# 1#) s of
              (# s, mba# #) ->
                case copyByteArray# ba1# 0# mba# 0# len1# s of
                  s ->
                    case writeWord8Array# mba# len1# sep# s of
                      s ->
                        case copyByteArray# ba2# 0# mba# (len1# +# 1#) len2# s of
                          s ->
                            case unsafeFreezeByteArray# mba# s of
                              (# s, ba# #) -> (# s, Utf8.Utf8 ba# #)
        )

-- PRIMITIVES

data MBA s
  = MBA# (MutableByteArray# s)

newByteArray :: Int -> ST s (MBA s)
newByteArray (I# len#) =
  ST $ \s ->
    case newByteArray# len# s of
      (# s, mba# #) -> (# s, MBA# mba# #)

freeze :: MBA s -> ST s Name
freeze (MBA# mba#) =
  ST $ \s ->
    case unsafeFreezeByteArray# mba# s of
      (# s, ba# #) -> (# s, Utf8.Utf8 ba# #)

writeWord8 :: MBA s -> Int -> Word8 -> ST s ()
writeWord8 (MBA# mba#) (I# offset#) (W8# w#) =
  ST $ \s ->
    case writeWord8Array# mba# offset# w# s of
      s -> (# s, () #)

copyToMBA :: Name -> MBA s -> ST s ()
copyToMBA (Utf8.Utf8 ba#) (MBA# mba#) =
  ST $ \s ->
    case copyByteArray# ba# 0# mba# 0# (sizeofByteArray# ba#) s of
      s -> (# s, () #)

-- COMMON NAMES

int :: Name
int = fromChars "Int"

float :: Name
float = fromChars "Float"

-- | D2's other four numeric types, which arrive together at
-- `docs/m1b-int.md` §I8 step 4. The /type/ of each lives in `Basics` beside
-- `Int` and `Float`, because `Type.Class.members` names it and `classes.md`
-- §0's defaulting reads that table; the module of the same name holds the
-- width's bounds and A10's conversions.
int64 :: Name
int64 = fromChars "Int64"

uint32 :: Name
uint32 = fromChars "UInt32"

uint64 :: Name
uint64 = fromChars "UInt64"

-- | An integer of any size, each platform's own (geng-lang
-- @m4-refine-wrap.md@ Dgmk30): in @Num@ and @Integral@, not in @Bits@,
-- whose shifts and counts need a width.
bigInt :: Name
bigInt = fromChars "BigInt"

float32 :: Name
float32 = fromChars "Float32"

-- | D342's four narrow types (`arithmetic.md` A12, `docs/m1b-narrow-int.md`),
-- declared in `Basics` for the same reason.
int8 :: Name
int8 = fromChars "Int8"

uint8 :: Name
uint8 = fromChars "UInt8"

int16 :: Name
int16 = fromChars "Int16"

uint16 :: Name
uint16 = fromChars "UInt16"

-- | The `Eq` class's name, which implicit structural derivation looks up in
-- `Basics` rather than in the module's environment (§G37).
eqClass :: Name
eqClass =
  fromChars "Eq"

-- | The `Ord` class's name, found the same way and for the same reason. §2.1
-- defines structural derivation for `Eq`, `Ord` and `Inspect`, and the third
-- has nowhere to be declared yet (§G24.3).
ordClass :: Name
ordClass =
  fromChars "Ord"

bool :: Name
bool = fromChars "Bool"

-- | `Basics.Order`, which a derived `compare` answers with as a derived `eq`
-- answers with 'bool'.
order :: Name
order = fromChars "Order"

-- | The `Inspect` class's name, and the module it is declared in — which is a
-- module of its own rather than `Basics`, because `inspect : a -> String` has
-- to name `String` and `String` imports `Basics` (§G24.3, §G43).
inspectClass :: Name
inspectClass =
  fromChars "Inspect"

inspectModule :: Name
inspectModule =
  fromChars "Inspect"

-- | The `Inbound` class, its module, and the one row every compiler-supplied
-- instance refers to (geng-lang `m2-interop.md` D422, §EI23).
inboundClass :: Name
inboundClass =
  fromChars "Inbound"

inboundModule :: Name
inboundModule =
  fromChars "Inbound"

inboundCheck :: Name
inboundCheck =
  fromChars "check"

-- | The `Migrate` class, its module, and the one row every compiler-supplied
-- instance refers to (geng-lang `m2-beam-toptier.md` D458): the check an
-- upgrade reads a value of the build before it with.
migrateClass :: Name
migrateClass =
  fromChars "Migrate"

migrateModule :: Name
migrateModule =
  fromChars "Migrate"

migrateCheck :: Name
migrateCheck =
  fromChars "check"

-- | The `Outbound` class, its module, and the one row every
-- compiler-supplied instance refers to (geng-lang `m2-interop.md` D428). It
-- is `Inbound`'s mirror: the way out of Geng through a row that takes
-- anything at all.
outboundClass :: Name
outboundClass =
  fromChars "Outbound"

outboundModule :: Name
outboundModule =
  fromChars "Outbound"

outboundOut :: Name
outboundOut =
  fromChars "out"

char :: Name
char = fromChars "Char"

string :: Name
string = fromChars "String"

-- | `classes.md` §1.2's closed classes, which `core` declares and
-- "Type.Class" is the meaning of (D135). They are named here rather than
-- spelled at the use site for the same reason 'int' and 'float' are.
--
-- Three of the four are `Basics`'s, because a closed class lives where its
-- operators are declared and `+`, `//` and `/` are all there. 'bits' is
-- `Bitwise`'s instead: its methods are spelled @and@, @or@ and @xor@, which
-- are `Basics`'s names for the `Bool` operations, and §G20 refuses a method
-- and a top-level value of one name in one module (D145,
-- `docs/m1b-int.md` §I12).
num :: Name
num = fromChars "Num"

integral :: Name
integral = fromChars "Integral"

fractional :: Name
fractional = fromChars "Fractional"

bits :: Name
bits = fromChars "Bits"

appendable :: Name
appendable = fromChars "Appendable"

bytes :: Name
bytes = fromChars "Bytes"

maybe :: Name
maybe = fromChars "Maybe"

result :: Name
result = fromChars "Result"

array :: Name
array = fromChars "Array"

dict :: Name
dict = fromChars "Dict"

task :: Name
task = fromChars "Task"

router :: Name
router = fromChars "Router"

cmd :: Name
cmd = fromChars "Cmd"

sub :: Name
sub = fromChars "Sub"

portError :: Name
portError = fromChars "PortError"

platform :: Name
platform = fromChars "Platform"

virtualDom :: Name
virtualDom = fromChars "VirtualDom"

debug :: Name
debug = fromChars "Debug"

debugger :: Name
debugger = fromChars "Debugger"

bitwise :: Name
bitwise = fromChars "Bitwise"

basics :: Name
basics = fromChars "Basics"

math :: Name
math = fromChars "Math"

utils :: Name
utils = fromChars "Utils"

negate :: Name
negate = fromChars "negate"

-- | The methods a literal is elaborated through where its type is a variable:
-- `Num`'s for an integer and `Fractional`'s for one with a point (D170,
-- `docs/m1b-classes.md` §G49).
fromInt :: Name
fromInt = fromChars "fromInt"

fromFloat :: Name
fromFloat = fromChars "fromFloat"

true :: Name
true = fromChars "True"

false :: Name
false = fromChars "False"

value :: Name
value = fromChars "Value"

node :: Name
node = fromChars "Node"

program :: Name
program = fromChars "Program"

_main :: Name
_main = fromChars "main"

_Main :: Name
_Main = fromChars "Main"

dollar :: Name
dollar = fromChars "$"

identity :: Name
identity = fromChars "identity"

