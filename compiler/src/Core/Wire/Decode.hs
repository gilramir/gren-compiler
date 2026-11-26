{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE NoPolyKinds #-}
{-# OPTIONS_GHC -Wall #-}

-- | Bytes to Core, against @schema/geng/core/v7.proto@.
--
-- __The reader enforces the canonical profile__ (§B7). C10 writes its seven
-- rules as properties of the writer; making them properties of the reader too
-- is what turns them from a convention into something checkable, and it is what
-- makes a subtle encoder bug — a field at the wrong position, a repeated field
-- that should have been singular — a loud failure at the next read rather than a
-- byte difference discovered at M4.
--
-- __The profile is why this module is short.__ Rule 1 says fields arrive in
-- ascending tag order, so a message is read by walking the schema's fields in
-- order and taking each one if it is next. That walk *is* rule 1's check: a
-- field out of position is simply not there when its turn comes, and is then an
-- unexpected tag at the end of the message. There is no field dispatch table, no
-- accumulator record and no post-hoc ordering check anywhere below.
--
-- What each rule costs here:
--
--   1. ascending order — free, as above
--   2. minimal varints — 'varint' refuses a redundant continuation byte
--   3. packed repeated scalars — /vacuous/. Only numeric scalars can be packed
--      and this schema has no repeated numeric scalar field at all.
--   4. no maps — 'fileTable' refuses entries that are not strictly ascending
--   5. absent, never present-with-default — 'defaulted' refuses the default
--   6. unknown fields — 'end' refuses anything left over
--   7. no @Any@, no extensions — nothing to do
module Core.Wire.Decode
  ( P,
    runP,
    moduleP,
    programP,
  )
where

import Control.Monad (unless, when)
import Core.AST
import Core.Prim qualified as Prim
import Core.Target qualified as Target
import Core.Whole qualified as Whole
import Core.Wire.Protobuf
import Data.Bits (shiftL, testBit, (.&.), (.|.))
import Data.ByteString qualified as BS
import Data.Coerce qualified as Coerce
import Data.Int (Int32, Int64)
import Data.IntMap.Strict qualified as IntMap
import Data.List qualified as List
import Data.Map qualified as Map
import Data.Maybe qualified as Maybe
import Data.Name qualified as Name
import Data.Set qualified as Set
import Data.Utf8 qualified as Utf8
import Data.Word (Word32, Word64, Word8)
import GHC.Float (castWord32ToFloat, castWord64ToDouble)
import Gren.ModuleName qualified as ModuleName
import Gren.Package qualified as Pkg

-- THE PARSER

-- | A slice of the file, and where in the file it starts. Submessage parsing is
-- slicing, which on a strict 'BS.ByteString' costs nothing, and the base keeps
-- an error's offset meaningful in the whole file rather than in the slice.
data Input = Input
  { _buf :: !BS.ByteString,
    _base :: !Int
  }

-- | The path an error will name, the module's three tables (D92, D93, D94), and
-- the span a span is written against (D95).
--
-- The tables are in the environment rather than threaded as arguments because
-- every string in the module is an index into one and there are thirty fields
-- that hold one; they are empty until 'withTable' and its two successors set
-- them, which 'moduleP' does the moment it has read tags 1, 2 and 3.
--
-- '_enclosing' is in the environment for the same reason and __costs the reader
-- nothing else__: rule 1 puts an 'Expr'\'s span at tags 2 to 6, ahead of the
-- @oneof@ that holds its children, so by the time a child is read the span it
-- is written against has already been reconstructed. One pass, as before.
data Env = Env
  { _path :: ![String],
    _strings :: !(Map.Map Int Str),
    _quals :: !(Map.Map Int QualName),
    _types :: !(Map.Map Int Type),
    _enclosing :: !(Maybe Span)
  }

-- | Every string in a module, as one type. 'Core.Wire.Encode' says why the
-- phantom parameter is coerced away here and nowhere else.
data WIRE_STRING

type Str = Utf8.Utf8 WIRE_STRING

unStr :: Str -> Utf8.Utf8 t
unStr = Coerce.coerce

newtype P a = P {unP :: Env -> Input -> Either Error (a, Input)}

instance Functor P where
  fmap f (P g) = P (\env i -> fmap (\(a, i') -> (f a, i')) (g env i))

instance Applicative P where
  pure a = P (\_ i -> Right (a, i))
  P f <*> P g =
    P
      ( \env i -> do
          (h, i1) <- f env i
          (a, i2) <- g env i1
          Right (h a, i2)
      )

instance Monad P where
  P g >>= f =
    P
      ( \env i -> do
          (a, i1) <- g env i
          unP (f a) env i1
      )

runP :: P a -> BS.ByteString -> Int -> Either Error a
runP p buf base =
  fmap fst (unP p (Env [] Map.empty Map.empty Map.empty Nothing) (Input buf base))

-- | Push a field name onto the path an error will name.
inField :: String -> P a -> P a
inField name (P g) = P (\env i -> g env {_path = name : _path env} i)

-- | Read @body@ with @sp@ as the enclosing span (D95). 'exprP' is the only
-- caller, for 'Core.Wire.Encode.within'\'s reason.
within :: Span -> P a -> P a
within sp (P g) = P (\env i -> g env {_enclosing = Just sp} i)

-- | The three coordinates of the enclosing span that a span is written against
-- — its start row, its start column and its end column — or the origin when
-- there is none.
enclosingBases :: P (Word32, Word32, Word32)
enclosingBases =
  P
    ( \env i ->
        Right
          ( case _enclosing env of
              Nothing -> (0, 0, 0)
              Just (Span _ startRow startCol _ endCol) -> (startRow, startCol, endCol),
            i
          )
    )

failAt :: Int -> String -> P a
failAt at why = P (\env _ -> Left (Error at (_path env) why))

failP :: String -> P a
failP why = P (\env i -> Left (Error (_base i) (_path env) why))

-- BYTES

takeByte :: P Word8
takeByte =
  P
    ( \env i ->
        case BS.uncons (_buf i) of
          Nothing -> Left (Error (_base i) (_path env) "ran off the end of the message")
          Just (w, rest) -> Right (w, Input rest (_base i + 1))
    )

takeBytes :: Int -> P BS.ByteString
takeBytes n = takeLength (fromIntegral n)

-- | A length as the message gave it, compared as a 'Word64' before it is
-- narrowed: a length of 2^63 or more narrowed to a negative 'Int' first,
-- passed the check, and 'BS.unsafeTake' read past the buffer
-- (geng-lang review-2026-11-21 B2).
takeLength :: Word64 -> P BS.ByteString
takeLength n =
  P
    ( \env i ->
        let have = BS.length (_buf i)
         in if fromIntegral have < n
              then Left (Error (_base i) (_path env) ("wanted " ++ show n ++ " bytes and the message has " ++ show have))
              else
                let k = fromIntegral n
                 in Right (BS.take k (_buf i), Input (BS.drop k (_buf i)) (_base i + k))
    )

isEnd :: P Bool
isEnd = P (\_ i -> Right (BS.null (_buf i), i))

offset :: P Int
offset = P (\_ i -> Right (_base i, i))

-- | Rule 2. A varint whose last byte is @0x00@ and which is longer than one
-- byte has a redundant group; ten bytes is the most any 64-bit value takes, and
-- the tenth may only carry the single bit that is left.
varint :: P Word64
varint =
  do
    start <- offset
    go start 0 0
  where
    go start !shift !acc =
      do
        w <- takeByte
        let acc' = acc .|. (fromIntegral (w .&. 0x7f) `shiftL` shift)
        if testBit w 7
          then
            if shift >= 63
              then failAt start "varint is longer than ten bytes"
              else go start (shift + 7) acc'
          else
            if shift > 0 && (w .&. 0x7f) == 0
              then failAt start "varint is not minimally encoded"
              else
                if shift == 63 && w > 1
                  then failAt start "varint overflows 64 bits"
                  else pure acc'

-- FIELDS

-- | Look at the next field's key without consuming it.
peekKey :: P (Maybe Word64)
peekKey =
  P
    ( \env i ->
        if BS.null (_buf i)
          then Right (Nothing, i)
          else case unP varint env i of
            Left e -> Left e
            Right (k, _) -> Right (Just k, i)
    )

-- | Take the field with this tag if it is the next one, and check its wire type.
next :: String -> Word32 -> WireType -> P a -> P (Maybe a)
next name tag wire body =
  do
    peeked <- peekKey
    case peeked of
      Just k | keyTag k == tag ->
        inField name $
          do
            here <- offset
            _ <- varint
            case keyWire k of
              Just w | w == wire -> Just <$> body
              _ -> failAt here ("field " ++ show tag ++ " has the wrong wire type")
      _ -> pure Nothing

-- | A field the schema has deleted and marked @reserved@ (@m1a-wire.md@ §B10).
--
-- Without this a producer that still writes one is told the field is out of
-- order, since its tag is below the message's highest; the truth is that it is
-- from before the deletion, and that is what a reader of the error needs.
removed :: String -> Word32 -> P ()
removed name tag =
  do
    here <- offset
    peeked <- peekKey
    case peeked of
      Just k
        | keyTag k == tag ->
            failAt here ("field " ++ show tag ++ " (" ++ name ++ ") was deleted from the schema and is reserved")
      _ -> pure ()

-- | A length-delimited payload, read by a parser that must consume all of it.
submessage :: P a -> P a
submessage body =
  do
    n <- varint
    slice <- takeLength n
    P
      ( \env i ->
          case unP body env (Input slice (_base i - fromIntegral n)) of
            Left e -> Left e
            Right (a, _) -> Right (a, i)
      )

-- | A message: its fields in order, then nothing left over.
--
-- @highest@ is the largest tag the message has, and it is the whole of what
-- distinguishes rule 1's failure from rule 6's in the error text.
message :: String -> Word32 -> P a -> P a
message name highest body =
  inField name $
    do
      a <- body
      done <- isEnd
      unless done $
        do
          here <- offset
          k <- peekKey
          case k of
            Nothing -> pure ()
            Just key ->
              let tag = keyTag key
               in failAt
                    here
                    ( if tag <= highest
                        then "field " ++ show tag ++ " is out of order or repeated"
                        else "unknown field " ++ show tag
                    )
      pure a

-- | An implicit-presence field: absent means the default, and the default
-- written out is rule 5's violation.
defaulted :: (Eq a, Show a) => String -> Word32 -> WireType -> a -> P a -> P a
defaulted name tag wire dflt body =
  do
    here <- offset
    got <- next name tag wire body
    case got of
      Nothing -> pure dflt
      Just a
        | a == dflt -> failAt here ("field " ++ show tag ++ " is present holding its default " ++ show a)
        | otherwise -> pure a

u32 :: String -> Word32 -> P Word32
u32 name tag =
  do
    here <- offset
    within32 here ("field " ++ show tag) =<< defaulted name tag WVarint (0 :: Word64) varint

-- | A varint that a 32-bit field holds. The value is refused past 32 bits
-- rather than narrowed, since a narrowed one reads as some other value (the
-- review's B5).
within32 :: Int -> String -> Word64 -> P Word32
within32 here what n
  | n > fromIntegral (maxBound :: Word32) = failAt here (what ++ " is " ++ show n ++ ", past 32 bits")
  | otherwise = pure (fromIntegral n)

-- | 'varint' for a 32-bit member of a oneof, refused past 32 bits.
varint32 :: P Word64
varint32 =
  do
    here <- offset
    fromIntegral <$> (within32 here "the varint" =<< varint)

-- | @sint32@, implicit presence. Absent is a zero delta, and a zero written out
-- is rule 5's violation — zigzag maps 0 to 0, so the raw varint is the test.
s32 :: String -> Word32 -> P Int32
s32 name tag =
  do
    here <- offset
    n <- within32 here ("field " ++ show tag) =<< defaulted name tag WVarint (0 :: Word64) varint
    pure (unzigzag32 (fromIntegral n))

-- | @bool@, implicit presence. Absent is 'False'; @False@ written out is rule
-- 5's violation, and anything but 0 or 1 is not a boolean at all.
bool_ :: String -> Word32 -> P Bool
bool_ name tag =
  do
    here <- offset
    got <- next name tag WVarint varint
    case got of
      Nothing -> pure False
      Just 1 -> pure True
      Just 0 -> failAt here ("field " ++ show tag ++ " is present holding its default False")
      Just n -> failAt here ("field " ++ show tag ++ " is " ++ show n ++ " and not a boolean")

-- | An enum, implicit presence. Absent means code 0, and code 0 written out is
-- rule 5's violation, so the zero constructor is reached only by absence.
enum_ :: String -> Word32 -> (Word32 -> Maybe a) -> P a
enum_ name tag from =
  do
    here <- offset
    code <- within32 here ("field " ++ show tag) =<< defaulted name tag WVarint (0 :: Word64) varint
    case from code of
      Just a -> pure a
      Nothing -> failAt here ("field " ++ show tag ++ " has no such enum value: " ++ show code)

-- | A length-delimited run of UTF-8 bytes. Only the string table holds these
-- now; everywhere else a string is an index into it (D92).
utf8 :: P Str
utf8 =
  do
    here <- offset
    n <- varint
    raw <- takeLength n
    if validUtf8 raw
      then pure (Utf8.fromByteString raw)
      else failAt here "string is not valid UTF-8"

-- | A 1-based index into the module's string table; 0 is the empty string and
-- is not an entry.
resolve :: Word64 -> P (Utf8.Utf8 t)
resolve 0 = pure (Utf8.fromByteString BS.empty)
resolve i =
  do
    table <- P (\env input -> Right (_strings env, input))
    case Map.lookup (fromIntegral i) table of
      Just s -> pure (unStr s)
      Nothing -> failP ("string index " ++ show i ++ " is past the end of the table")

-- | A string field, implicit presence. Absent is index 0 is the empty string,
-- which is what an absent `string` meant in version 1, and index 0 written out
-- is rule 5's violation.
text :: String -> Word32 -> P (Utf8.Utf8 t)
text name tag = resolve =<< defaulted name tag WVarint (0 :: Word64) varint

-- | A @string@ written out rather than interned, implicit presence: absent is
-- the empty string, and an empty one written out is rule 5's violation. Only
-- @Program@ has such fields, since it carries no table to index into.
plainText :: String -> Word32 -> P (Utf8.Utf8 t)
plainText name tag =
  do
    here <- offset
    got <- next name tag WBytes utf8
    case got of
      Nothing -> pure (Utf8.fromByteString BS.empty)
      Just s
        | Utf8.size s == 0 -> failAt here ("field " ++ show tag ++ " is present holding its default \"\"")
        | otherwise -> pure (unStr s)

-- | A @oneof@ member of string type: always written, so index 0 is legitimate.
indexText :: P (Utf8.Utf8 t)
indexText = resolve =<< varint

-- | An @optional@ string: explicit presence, so index 0 is a legitimate value.
optText :: String -> Word32 -> P (Maybe (Utf8.Utf8 t))
optText name tag =
  do
    got <- next name tag WVarint varint
    case got of
      Nothing -> pure Nothing
      Just i -> Just <$> resolve i

msg :: String -> Word32 -> P a -> P a
msg name tag body =
  do
    got <- next name tag WBytes (submessage body)
    case got of
      Just a -> pure a
      Nothing -> failP ("field " ++ show tag ++ " (" ++ name ++ ") is missing")

optMsg :: String -> Word32 -> P a -> P (Maybe a)
optMsg name tag body = next name tag WBytes (submessage body)

rep :: String -> Word32 -> P a -> P [a]
rep name tag body = go id
  where
    go acc =
      do
        got <- next name tag WBytes (submessage body)
        case got of
          Nothing -> pure (acc [])
          Just a -> go (acc . (a :))

-- | @repeated uint32@, packed — rule 3\'s first instance in this schema, since
-- version 2 turned a list of names into a list of indices. An absent field is
-- the empty list, and a present-but-empty one is rule 5\'s violation.
repText :: String -> Word32 -> P [Utf8.Utf8 t]
repText name tag =
  do
    here <- offset
    got <- next name tag WBytes (submessage packedVarints)
    case got of
      Nothing -> pure []
      Just [] -> failAt here ("field " ++ show tag ++ " is present holding its default []")
      Just indices -> mapM resolve indices

-- | Varints to the end of a packed payload.
packedVarints :: P [Word64]
packedVarints = go id
  where
    go acc =
      do
        done <- isEnd
        if done
          then pure (acc [])
          else do
            n <- varint
            go (acc . (n :))

-- | The table, and the two things about it a second frontend has to reproduce:
-- every entry non-empty, and the whole in strictly ascending UTF-8 byte order.
-- Checked rather than assumed, for C10\'s reason — two frontends that disagreed
-- about the order would produce two files with the same meaning and different
-- bytes.
stringTable :: P [Str]
stringTable = go id
  where
    go acc =
      do
        got <- next "strings" 1 WBytes utf8
        case got of
          Nothing -> pure (acc [])
          Just s -> go (acc . (s :))

withTable :: [Str] -> P a -> P a
withTable strings body =
  do
    unless (all ((> 0) . Utf8.size) strings) $
      failP "the string table has an empty entry"
    unless (and (zipWith (<) strings (drop 1 strings))) $
      failP "the string table is not in strictly ascending UTF-8 byte order"
    let table = Map.fromList (zip [1 ..] strings)
    P (\env input -> unP body env {_strings = table} input)

-- QUALIFIED NAMES (D93)

-- | A 1-based index into the module's name table. Zero is absent, and every
-- qualified-name field in the schema is required where it appears, so a zero is
-- always an error.
resolveQual :: Word64 -> P QualName
resolveQual 0 = failP "a qualified-name field is absent"
resolveQual i =
  do
    table <- P (\env input -> Right (_quals env, input))
    case Map.lookup (fromIntegral i) table of
      Just q -> pure q
      Nothing -> failP ("qualified-name index " ++ show i ++ " is past the end of the table")

-- | A qualified-name field. Every one is required where it appears, so an
-- absent field is reported the way 'msg' reported it in version 2.
qual :: String -> Word32 -> P QualName
qual name tag =
  do
    got <- next name tag WVarint varint
    case got of
      Nothing -> failP ("field " ++ show tag ++ " (" ++ name ++ ") is missing")
      Just i -> resolveQual i

-- | @repeated uint32@ of qualified names, packed like 'repText'.
repQual :: String -> Word32 -> P [QualName]
repQual name tag =
  do
    here <- offset
    got <- next name tag WBytes (submessage packedVarints)
    case got of
      Nothing -> pure []
      Just [] -> failAt here ("field " ++ show tag ++ " is present holding its default []")
      Just indices -> mapM resolveQual indices

-- TYPES (D94)

-- | A 1-based index into the module's type table. Zero is absent, and no type
-- field in the schema is optional, so a zero is always an error.
resolveType :: Word64 -> P Type
resolveType 0 = failP "a type field is absent"
resolveType i =
  do
    table <- P (\env input -> Right (_types env, input))
    case Map.lookup (fromIntegral i) table of
      Just t -> pure t
      Nothing -> failP ("type index " ++ show i ++ " is past the end of the table")

-- | A type field. Every one is required where it appears.
--
-- __A forward reference inside the table itself lands here__, and says the same
-- thing: while the table is being read the environment holds only the entries
-- already read, so an entry that names a later one is "past the end of the
-- table". That is the whole cost of hash-consing to the reader, and it is why
-- D94 orders entries by height.
typ :: String -> Word32 -> P Type
typ name tag =
  do
    got <- next name tag WVarint varint
    case got of
      Nothing -> failP ("field " ++ show tag ++ " (" ++ name ++ ") is missing")
      Just i -> resolveType i

-- | @repeated uint32@ of types, packed like 'repText'.
repType :: String -> Word32 -> P [Type]
repType name tag =
  do
    here <- offset
    got <- next name tag WBytes (submessage packedVarints)
    case got of
      Nothing -> pure []
      Just [] -> failAt here ("field " ++ show tag ++ " is present holding its default []")
      Just indices -> mapM resolveType indices

qualTable :: P [QualName]
qualTable = go id
  where
    go acc =
      do
        got <- next "names" 2 WBytes (submessage qualEntryP)
        case got of
          Nothing -> pure (acc [])
          Just q -> go (acc . (q :))

qualEntryP :: P QualName
qualEntryP =
  message "QualName" 2 $
    do
      home <- msg "home" 1 moduleNameP
      name <- text "name" 2
      pure (QualName home name)

-- | D93\'s order, checked over the content the way it is stated.
--
-- Not the derived @Ord QualName@, which compares '_qnHome' first and therefore
-- the /module/ before the /package/ — a perfectly good total order and a
-- surprising one for a second frontend to have to reproduce. C6\'s discipline is
-- that an order which is not written down is a dependency on a container\'s
-- implementation, and the derived instance is exactly that hazard: it is right
-- there, it works, and only reading it says what it does.
withQualTable :: [QualName] -> P a -> P a
withQualTable quals body =
  do
    let keys = map sortKey quals
    unless (and (zipWith (<) keys (drop 1 keys))) $
      failP "the qualified-name table is not in ascending (package, module, name) order"
    let table = Map.fromList (zip [1 ..] quals)
    P (\env input -> unP body env {_quals = table} input)

-- | (package, module, name), each as UTF-8 bytes — which is what
-- @Ord (Utf8 t)@ is, checked rather than assumed.
sortKey :: QualName -> (Str, Str, Str)
sortKey (QualName (ModuleName.Canonical package modul) name) =
  (Pkg.toUtf8 package, asStr modul, asStr name)

asStr :: Utf8.Utf8 t -> Str
asStr = Coerce.coerce

-- | The type table (D94), read one entry at a time with the entries before it
-- already in scope.
--
-- That is what hash-consing costs the reader and the whole of it: an entry's
-- nested types are indices into this same table, so the environment has to grow
-- as the table is read. It stays one pass because D94 orders entries by height
-- and a type is taller than everything inside it.
typeTable :: P [Type]
typeTable = go Map.empty (1 :: Int) id
  where
    go table n acc =
      do
        got <- withSoFar table (next "types" 3 WBytes (submessage typeEntryP))
        case got of
          Nothing -> pure (acc [])
          Just t -> go (Map.insert n t table) (n + 1) (acc . (t :))

    withSoFar table p = P (\env input -> unP p env {_types = table} input)

-- | D94\'s order, checked over the content the way it is stated: by height,
-- then the constructor\'s tag, then the member\'s fields left to right, each
-- list by its length and then element by element, and every leaf as its index
-- in the table it points into.
--
-- __This is a second statement of the order, not a shared one__, and that is
-- deliberate for the reason D93\'s @sortKey@ is: the encoder sorts and the
-- reader checks, so a drift between them fails every module in the corpus
-- rather than producing two files with the same meaning and different bytes.
-- The reverse maps below are what make the two statements comparable by eye —
-- the encoder looks an index up, and this looks the same index up backwards.
withTypeTable :: [Str] -> [QualName] -> [Type] -> P a -> P a
withTypeTable strings quals types body =
  do
    let strIx = Map.fromList (zip strings [1 :: Int ..])
        qualIx = Map.fromList (zip quals [1 :: Int ..])
        typeIx = IntMap.fromList (zip (map typeId types) [1 :: Int ..])
        keys = map (\t -> (typeHeight t, typeSortKey strIx qualIx typeIx t)) types
    unless (and (zipWith (<) keys (drop 1 keys))) $
      failP "the type table is not in ascending (height, content) order"
    let table = Map.fromList (zip [1 ..] types)
    P (\env input -> unP body env {_types = table} input)

-- | Types are looked up by id (D743, @m3-sweep.md@ §SW44): equal types are one
-- interned value, so a look-up compares integers and not whole types.
typeSortKey :: Map.Map Str Int -> Map.Map QualName Int -> IntMap.IntMap Int -> Type -> [Int]
typeSortKey strings quals types = keyOf
  where
    keyOf t =
      case t of
        TVar name -> [1, strIx name]
        TCon name args -> 2 : qualIx name : counted [[typeIx a] | a <- args]
        TFun args result -> 3 : counted [[typeIx a] | a <- args] ++ [typeIx result]
        TRecord fields row ->
          4
            : counted [[strIx f, typeIx ft] | (f, ft) <- fields]
            ++ maybe [0] (\r -> [1, strIx r]) row
            -- a named record's alias (TO31), after everything an unnamed one
            -- has, so an unnamed record's key is what it was
            ++ maybe [] (\a -> [1, qualIx a]) (recordAlias t)
        TForall vars constraints body ->
          5
            : counted [[strIx v] | v <- vars]
            ++ counted [[qualIx c, typeIx ct] | CClass c ct <- constraints]
            ++ [typeIx body]

    counted xs = length xs : concat xs

    strIx s = if Utf8.size s == 0 then 0 else Map.findWithDefault 0 (asStr s) strings
    qualIx q = Map.findWithDefault 0 q quals
    typeIx t = IntMap.findWithDefault 0 (typeId t) types

-- | A @oneof@: exactly one member, and it is written even when it holds its
-- type's default, so there is no rule 5 here.
oneof :: String -> [(Word32, WireType, P a)] -> P a
oneof name members =
  inField name $
    do
      here <- offset
      peeked <- peekKey
      case peeked of
        Nothing -> failAt here (name ++ " has no member set")
        Just key ->
          case lookupMember (keyTag key) members of
            Nothing -> failAt here (name ++ " has no member " ++ show (keyTag key))
            Just (wire, body) ->
              do
                _ <- varint
                case keyWire key of
                  Just w | w == wire -> body
                  _ -> failAt here (name ++ " member " ++ show (keyTag key) ++ " has the wrong wire type")

lookupMember :: Word32 -> [(Word32, WireType, P a)] -> Maybe (WireType, P a)
lookupMember _ [] = Nothing
lookupMember tag ((t, w, p) : rest)
  | t == tag = Just (w, p)
  | otherwise = lookupMember tag rest

-- | Rule 3 is vacuous and this is where it would go: nothing in the schema is a
-- repeated numeric scalar, so nothing is ever packed, and a length-delimited
-- payload on a varint field is caught as a wire-type mismatch by 'next'.

-- UTF-8

-- | Whether the bytes are well-formed UTF-8, by the Unicode table: no
-- overlongs, no surrogates, nothing above U+10FFFF. 'Utf8.fromByteString' takes
-- bytes as they stand, so this is where the question is asked — the alternative
-- is a 'Core.AST.Text' that is not text, which is exactly what C10's
-- byte-identical gate cannot rest on.
validUtf8 :: BS.ByteString -> Bool
validUtf8 = go . BS.unpack
  where
    go [] = True
    go (b : rest)
      | b < 0x80 = go rest
      | b < 0xc2 = False
      | b < 0xe0 = cont 1 rest
      | b == 0xe0 = range 0xa0 0xbf 1 rest
      | b < 0xed = cont 2 rest
      | b == 0xed = range 0x80 0x9f 1 rest
      | b < 0xf0 = cont 2 rest
      | b == 0xf0 = range 0x90 0xbf 2 rest
      | b < 0xf4 = cont 3 rest
      | b == 0xf4 = range 0x80 0x8f 2 rest
      | otherwise = False

    cont 0 rest = go rest
    cont n (b : rest) | b >= 0x80 && b <= 0xbf = cont (n - 1 :: Int) rest
    cont _ _ = False

    range lo hi n (b : rest) | b >= lo && b <= hi = cont n rest
    range _ _ _ _ = False

-- NAMES

moduleNameP :: P ModuleName.Canonical
moduleNameP =
  message "ModuleName" 4 $
    do
      removed "author" 1
      removed "project" 2
      modul <- text "module" 3
      package <- text "package" 4
      pure (ModuleName.Canonical (Pkg.fromUtf8 (package :: Str)) modul)

-- SPANS

-- | A span, as version 5 writes it: not a message at all but five fields
-- inlined into whichever of 'Expr' and 'Binder' carries it, at five consecutive
-- tags starting at @tag@ (D95).
--
-- @file@ is absolute. The start is a delta against the enclosing span's start,
-- @end_row@ against this span's own start row and @end_col@ against the
-- enclosing span's end column — three bases rather than two, because the corpus
-- says rows and columns are predicted by different things and
-- 'Core.Wire.Encode.spanEnc' says by what. Nothing here needs a second pass:
-- 'within' has already put the enclosing span in the environment, because rule
-- 1 delivered it before this message's children existed.
spanP :: Word32 -> P Span
spanP tag =
  do
    file <- u32 "span_file" tag
    dsr <- s32 "span_start_row" (tag + 1)
    dsc <- s32 "span_start_col" (tag + 2)
    der <- s32 "span_end_row" (tag + 3)
    dec <- s32 "span_end_col" (tag + 4)
    (prow, pcol, pend) <- enclosingBases
    sr <- coord "span_start_row" prow dsr
    sc <- coord "span_start_col" pcol dsc
    er <- coord "span_end_row" sr der
    ec <- coord "span_end_col" pend dec
    pure (Span (FileId (fromIntegral file)) sr sc er ec)

-- | A coordinate, from the base it was written against and the delta that was
-- written. A row and a column are 'Word32' and a delta is signed, so a file
-- that drives one out of range is refused here rather than wrapping round to
-- four billion.
--
-- __This is the check @harness\/wire.py@ cannot make__, and it is D92's blind
-- spot one step further along: the schema says @sint32@ and cannot say that the
-- field is a delta, let alone what it is a delta from. The second codec
-- round-trips the number it finds and is right to; only this reader knows what
-- it means.
coord :: String -> Word32 -> Int32 -> P Word32
coord name base d =
  let n = fromIntegral base + fromIntegral d :: Int64
   in if n < 0 || n > 0xFFFFFFFF
        then failP (name ++ " resolves to " ++ show n ++ ", which is not a position")
        else pure (fromIntegral n)

-- | Rule 4: a map is a repeated key-value message sorted by key, and "sorted"
-- is checked rather than assumed. Two frontends that disagreed about the order
-- would produce two files with the same meaning and different bytes, which is
-- the one thing C10 exists to prevent.
fileTable :: [(FileId, ModuleName.Canonical)] -> P FileTable
fileTable entries =
  do
    let keys = map fst entries
    unless (and (zipWith (<) keys (drop 1 keys))) $
      failP "the file table is not in strictly ascending key order"
    pure (Map.fromList entries)

fileEntryP :: P (FileId, ModuleName.Canonical)
fileEntryP =
  message "FileEntry" 2 $
    do
      i <- u32 "id" 1
      home <- msg "name" 2 moduleNameP
      pure (FileId (fromIntegral i), home)

-- TYPES

-- | One entry of the table, and the only place a type is spelled out. Every
-- other appearance is an index, including the ones inside this message.
typeEntryP :: P Type
typeEntryP =
  message "Type" 5 $
    oneof
      "type"
      [ (1, WVarint, TVar <$> indexText),
        (2, WBytes, submessage tconP),
        (3, WBytes, submessage tfunP),
        (4, WBytes, submessage trecordP),
        (5, WBytes, submessage tforallP)
      ]

tconP :: P Type
tconP =
  message "TCon" 2 $
    do
      name <- qual "name" 1
      args <- repType "args" 2
      pure (TCon name args)

tfunP :: P Type
tfunP =
  message "TFun" 2 $
    do
      args <- repType "args" 1
      result <- typ "result" 2
      pure (TFun args result)

trecordP :: P Type
trecordP =
  message "TRecord" 3 $
    do
      fields <- rep "fields" 1 fieldTypeP
      row <- optText "row" 2
      -- the alias a closed record is written as (TO31), absent for none
      alias <- next "alias" 3 WVarint varint >>= traverse resolveQual
      case (alias, row) of
        (Nothing, _) -> pure (TRecord fields row)
        (Just a, Nothing) -> pure (namedRecord a fields)
        (Just _, Just _) -> failP "an open record names an alias"

fieldTypeP :: P (Field, Type)
fieldTypeP =
  message "FieldType" 2 $
    do
      field <- text "field" 1
      t <- typ "type" 2
      pure (field, t)

tforallP :: P Type
tforallP =
  message "TForall" 3 $
    do
      vars <- repText "vars" 1
      constraints <- rep "constraints" 2 constraintP
      body <- typ "body" 3
      pure (TForall vars constraints body)

constraintP :: P Constraint
constraintP =
  message "Constraint" 2 $
    do
      cls <- qual "class_name" 1
      t <- typ "type" 2
      pure (CClass cls t)

-- DECLARATIONS

dataDeclP :: P DataDecl
dataDeclP =
  message "DataDecl" 6 $
    do
      name <- qual "name" 1
      params <- repText "params" 2
      transparency <- enum_ "transparency" 3 transparencyFromCode
      ctors <- rep "ctors" 4 ctorP
      classes <- repQual "classes" 5
      affine <- bool_ "affine" 6
      pure (DataDecl name params transparency ctors classes affine)

ctorP :: P Ctor
ctorP =
  message "Ctor" 6 $
    do
      name <- qual "name" 1
      tag <- u32 "tag" 2
      fields <- repType "fields" 3
      here <- offset
      refinement <- optMsg "refinement" 4 namedP
      doc <- optText "doc" 5
      elementsAt <- offset
      elements <- rep "elements" 6 namedP
      case refinement of
        Just n
          | _namedPath n /= [StepArg 0] || length fields /= 1 ->
              failAt here "a constructor's refinement is not of its one argument"
        _
          | not (all (fieldElementOfArg . _namedPath) elements) || (not (null elements) && length fields /= 1) ->
              failAt elementsAt "a constructor's element is not of its one argument's field"
          | otherwise ->
              pure (Ctor name (fromIntegral tag) fields refinement elements doc)
  where
    -- @[StepArg 0, StepField f .., StepElement]@ or its key's (geng-lang
    -- m4-refine-wrap.md §WR62)
    fieldElementOfArg path =
      case path of
        StepArg 0 : rest@(StepField _ : _) ->
          case reverse rest of
            last_ : inner -> (last_ == StepElement || last_ == StepKey) && all isFieldStep inner
            [] -> False
        _ -> False
    isFieldStep st = case st of StepField _ -> True; _ -> False

transparencyFromCode :: Word32 -> Maybe Transparency
transparencyFromCode 0 = Just Transparent
transparencyFromCode 1 = Just Abstract
transparencyFromCode _ = Nothing

opennessFromCode :: Word32 -> Maybe Openness
opennessFromCode 0 = Just Open
opennessFromCode 1 = Just Closed
opennessFromCode _ = Nothing

originFromCode :: Word32 -> Maybe Origin
originFromCode 0 = Just Derived
originFromCode 1 = Just Written
originFromCode _ = Nothing

classDeclP :: P ClassDecl
classDeclP =
  message "ClassDecl" 4 $
    do
      name <- qual "name" 1
      param <- text "param" 2
      openness <- enum_ "openness" 3 opennessFromCode
      methods <- rep "methods" 4 methodSigP
      pure (ClassDecl name param openness methods)

methodSigP :: P (Name.Name, Type)
methodSigP =
  message "MethodSig" 2 $
    do
      name <- text "name" 1
      t <- typ "type" 2
      pure (name, t)

instanceDeclP :: P InstanceDecl
instanceDeclP =
  message "InstanceDecl" 4 $
    do
      cls <- qual "class_name" 1
      head_ <- typ "head" 2
      origin <- enum_ "origin" 3 originFromCode
      methods <- rep "methods" 4 methodImplP
      pure (InstanceDecl cls head_ origin methods)

methodImplP :: P (Name.Name, Expr)
methodImplP =
  message "MethodImpl" 2 $
    do
      name <- text "name" 1
      body <- msg "body" 2 exprP
      pure (name, body)

-- MODULE

moduleP :: P Module
moduleP =
  message "Module" 22 $
    do
      strings <- stringTable
      withTable strings $
        do
          quals <- qualTable
          withQualTable quals $
            do
              types <- typeTable
              withTypeTable strings quals types moduleBodyP

moduleBodyP :: P Module
moduleBodyP =
  do
    name <- msg "name" 4 moduleNameP
    entries <- rep "files" 5 fileEntryP
    files <- fileTable entries
    dataDecls <- rep "data_decls" 6 dataDeclP
    classes <- rep "classes" 7 classDeclP
    instances <- rep "instances" 8 instanceDeclP
    defs <- rep "defs" 9 bindP
    defsRec <- rep "defs_rec" 10 recGroupP
    exports <- repQual "exports" 11
    -- Effect managers and ports left with @Platform@ (@m1b-source.md@ §SO19,
    -- D274).
    removed "manager" 12
    removed "ports" 13
    main_ <- optMsg "main" 14 mainP
    here <- offset
    externs <- rep "externs" 15 externP
    let bound = Set.fromList (map (_binderName . _bindBinder) defs)
    case [e | e <- externs, _externHasBody e /= Set.member (_binderName (_externBinder e)) bound] of
      [] -> pure ()
      e : _
        | _externHasBody e ->
            failAt here ("the extern " ++ Name.toChars (_binderName (_externBinder e)) ++ " has a body and no binding of its name")
        | otherwise ->
            failAt here ("the extern " ++ Name.toChars (_binderName (_externBinder e)) ++ " has no body and a binding of its name")
    there <- offset
    inline <- repQual "inline" 16
    case [q | q@(QualName home n) <- inline, home /= name || not (Set.member n bound)] of
      [] -> pure ()
      QualName home n : _ ->
        failAt there ("inline names " ++ Name.toChars (ModuleName._module home) ++ "." ++ Name.toChars n ++ ", which is not a binding of this module")
    if List.sort inline /= inline || length (List.nub inline) /= length inline
      then failAt there "inline is not sorted by name, or names one binding twice"
      else pure ()
    aliasesAt <- offset
    aliases <- rep "aliases" 17 aliasP
    let aliasNames = map _aliasName aliases
    case [q | q@(QualName home _) <- aliasNames, home /= name] of
      [] -> pure ()
      QualName _ n : _ ->
        failAt aliasesAt ("the alias " ++ Name.toChars n ++ " is not this module's")
    if List.sort aliasNames /= aliasNames || length (List.nub aliasNames) /= length aliasNames
      then failAt aliasesAt "aliases is not sorted by name, or names one alias twice"
      else pure ()
    signaturesAt <- offset
    signatures <- rep "signatures" 18 signatureP
    let starts = map (spanStart . _binderSpan . _sigBinder) signatures
    if not (strictlyAscending starts)
      then failAt signaturesAt "signatures is not sorted by where each binder starts, or has two that start together"
      else pure ()
    typedAt <- offset
    typed <- rep "typed" 19 binderP
    if not (strictlyAscending (map (spanStart . _binderSpan) typed))
      then failAt typedAt "typed is not sorted by where each binder starts, or has two that start together"
      else pure ()
    measuresAt <- offset
    measures <- repQual "measures" 20
    case [q | q@(QualName home n) <- measures, home /= name || not (Set.member n bound)] of
      [] -> pure ()
      QualName home n : _ ->
        failAt measuresAt ("measures names " ++ Name.toChars (ModuleName._module home) ++ "." ++ Name.toChars n ++ ", which is not a binding of this module")
    if List.sort measures /= measures || length (List.nub measures) /= length measures
      then failAt measuresAt "measures is not sorted by name, or names one binding twice"
      else pure ()
    meantAt <- offset
    meant <- rep "meant" 21 meantP
    if not (strictlyAscending (map (spanStart . _meantSpan) meant))
      then failAt meantAt "meant is not sorted by where each mark starts, or has two that start together"
      else pure ()
    candidatesAt <- offset
    candidates <- repQual "candidates" 22
    case [q | q@(QualName home n) <- candidates, home /= name || not (Set.member n bound)] of
      [] -> pure ()
      QualName home n : _ ->
        failAt candidatesAt ("candidates names " ++ Name.toChars (ModuleName._module home) ++ "." ++ Name.toChars n ++ ", which is not a binding of this module")
    if List.sort candidates /= candidates || length (List.nub candidates) /= length candidates
      then failAt candidatesAt "candidates is not sorted by name, or names one binding twice"
      else pure ()
    pure
      Module
        { _moduleName = name,
          _moduleFiles = files,
          _moduleData = dataDecls,
          _moduleClasses = classes,
          _moduleInstances = instances,
          _moduleDefs = defs,
          _moduleDefsRec = defsRec,
          _moduleExports = exports,
          _moduleMain = main_,
          _moduleExterns = externs,
          _moduleInline = inline,
          _moduleAliases = aliases,
          _moduleSignatures = signatures,
          _moduleTyped = typed,
          _moduleMeasures = measures,
          _moduleMeant = meant,
          _moduleCandidates = candidates
        }

-- | A @meant@ mark (geng-lang @m4-refine-t1.md@ TO23): its reason and its
-- span.
meantP :: P Meant
meantP =
  message "Meant" 6 $
    do
      reason <- qual "reason" 1
      s <- spanP 2
      pure (Meant reason s)

-- | A signature (D824): its binder, then at least one name, in the order
-- they are written, which is the order their spans start in. A name has a
-- step or more, and has source text exactly when it has a predicate (D812).
signatureP :: P Signature
signatureP =
  message "Signature" 2 $
    do
      b <- msg "binder" 1 binderP
      here <- offset
      nameds <- rep "named" 2 namedP
      if null nameds
        then failAt here "a signature names nothing"
        else
          if strictlyAscending (map (spanStart . _binderSpan . _namedBinder) nameds)
            then pure (Signature b nameds)
            else failAt here "a signature's names are not in the order their spans start"

namedP :: P Named
namedP =
  message "Named" 8 $
    do
      here <- offset
      got <- next "path" 1 WBytes (submessage packedVarints)
      path <-
        case got of
          Nothing -> failAt here "a name has no path"
          Just [] -> failAt here "field 1 is present holding its default []"
          Just codes -> map stepOf <$> mapM (within32 here "a path step") codes
      b <- msg "binder" 2 binderP
      predicate <- optMsg "predicate" 3 exprP
      sourceAt <- offset
      source <- text "source" 4
      taken <- bool_ "taken" 5
      elementAt <- offset
      element <- bool_ "element" 6
      key <- bool_ "key" 7
      fieldsAt <- offset
      -- the field steps after the positional ones (geng-lang
      -- m4-refine-wrap.md §WR61, Dgmk40)
      fields <- repText "fields" 8
      if Utf8.isEmpty source /= Maybe.isNothing predicate
        then failAt sourceAt "a name has source text without a predicate, or a predicate without its source text"
        else
          if element && key
            then failAt elementAt "a name is both an element and a key"
            else
              if not (null fields) && not (element || key)
                then failAt fieldsAt "a name has a field step and is neither an element nor a key"
                else pure (Named (path ++ map StepField fields ++ [StepElement | element] ++ [StepKey | key]) b predicate source taken)
  where
    stepOf code =
      if code == 0 then StepResult else StepArg (fromIntegral code - 1)

spanStart :: Span -> (Word32, Word32)
spanStart (Span _ row col _ _) = (row, col)

strictlyAscending :: (Ord a) => [a] -> Bool
strictlyAscending xs = and (zipWith (<) xs (drop 1 xs))

aliasP :: P Alias
aliasP =
  message "Alias" 5 $
    do
      name <- qual "name" 1
      params <- repText "params" 2
      tipe <- typ "type" 3
      here <- offset
      invariant <- optMsg "invariant" 4 namedP
      elementsAt <- offset
      elements <- rep "elements" 5 fieldElementP
      case invariant of
        Just n
          | _namedPath n /= [StepArg 0] || not (null params) ->
              failAt here "an alias's invariant is not of its record, or the alias has parameters"
        _
          | any (\fe -> _namedPath (_feNamed fe) /= [StepArg 0, StepElement]) elements || (not (null elements) && not (null params)) ->
              failAt elementsAt "an alias's field element is not of its record's field, or the alias has parameters"
          | otherwise ->
              pure (Alias name params tipe invariant elements)

-- | An element a record alias's field names (§WR32, Dgmk28).
fieldElementP :: P FieldElement
fieldElementP =
  message "FieldElement" 3 $
    FieldElement
      <$> text "field" 1
      <*> text "record" 2
      <*> msg "named" 3 namedP

-- THE PROGRAM

-- | The whole-program message (D378). It indexes into no table, so it is
-- parsed outside the three 'withTable' scopes 'moduleP' sets up.
programP :: P Whole.Program
programP =
  message "Program" 4 $
    do
      roots <- rep "roots" 1 rootP
      target <- enum_ "target" 2 targetOf
      mode <- enum_ "mode" 3 modeOf
      runtime <- enum_ "runtime" 4 runtimeOf
      pure (Whole.Program roots target mode runtime)

rootP :: P Whole.Root
rootP =
  message "Root" 3 $
    do
      package <- plainText "package" 1
      modul <- plainText "module" 2
      name <- plainText "name" 3
      pure (Whole.Root (ModuleName.Canonical (Pkg.fromUtf8 (package :: Str)) modul) name)

targetOf :: Word32 -> Maybe Target.Target
targetOf 0 = Just Target.Beam
targetOf 1 = Just Target.Js
targetOf 2 = Just Target.Native
targetOf 3 = Just Target.Wasm
targetOf _ = Nothing

modeOf :: Word32 -> Maybe Whole.Mode
modeOf 0 = Just Whole.Dev
modeOf 1 = Just Whole.Prod
modeOf _ = Nothing

runtimeOf :: Word32 -> Maybe Whole.Runtime
runtimeOf 0 = Just Whole.Common
runtimeOf 1 = Just Whole.Browser
runtimeOf 2 = Just Whole.Node
runtimeOf 3 = Just Whole.Host
runtimeOf _ = Nothing

-- | D196, and three rules the schema cannot state: an extern has at least one
-- implementation, its implementations are in strictly ascending language order
-- (so one per language, and one encoding of the set), and each has the names
-- D77's table gives its language. A fourth is the module's, since it needs the
-- bindings: an extern has a body exactly when a binding has its name (D222).
externP :: P Extern
externP =
  message "Extern" 4 $
    do
      here <- offset
      binder <- msg "binder" 1 binderP
      impls <- rep "impls" 2 externImplP
      isPure <- bool_ "pure" 3
      hasBody <- bool_ "has_body" 4
      let languages = map _implLanguage impls
      when (null impls) $
        failAt here "an extern has no implementation"
      unless (and (zipWith (<) languages (drop 1 languages))) $
        failAt here "an extern's implementations are not in strictly ascending language order"
      pure (Extern binder impls isPure hasBody)

externImplP :: P ExternImpl
externImplP =
  message "ExternImpl" 2 $
    do
      here <- offset
      language <- enum_ "language" 1 externLanguageFromCode
      names <- repText "names" 2
      let wanted = if language == ExternC then 1 else 2
      unless (length names == wanted) $
        failAt here ("an extern in this language takes " ++ show wanted ++ " names and this one has " ++ show (length names))
      pure (ExternImpl language names)

externLanguageFromCode :: Word32 -> Maybe ExternLanguage
externLanguageFromCode 0 = Just ExternJs
externLanguageFromCode 1 = Just ExternErlang
externLanguageFromCode 2 = Just ExternC
externLanguageFromCode _ = Nothing

recGroupP :: P [QualName]
recGroupP = message "RecGroup" 1 (repQual "names" 1)

-- | C19. One kind is left, and the others' values are reserved (§SO19, D274);
-- so is @flags@, which only a @Program@ main carried.
mainP :: P Main
mainP =
  message "Main" 2 $
    do
      here <- offset
      code <- defaulted "kind" 1 WVarint (0 :: Word64) varint
      removed "flags" 2
      case code of
        3 -> pure MainTask
        _ -> failAt here ("no such main kind: " ++ show code)

-- EXPRESSIONS

exprP :: P Expr
exprP =
  message "Expr" 27 $
    do
      t <- typ "type" 1
      s <- spanP 2
      node <- within s nodeP
      pure (Expr node t s)

-- | The @oneof@, at tags 7 to 27: D95 inlined a span into 'Expr' and every
-- member moved up by four to make room for it.
nodeP :: P Expr_
nodeP =
  oneof
    "node"
    [ (7, WVarint, EVar <$> indexText),
      (8, WVarint, EGlobal <$> (resolveQual =<< varint)),
      (9, WBytes, ELit <$> submessage literalP),
      (10, WBytes, submessage (absP ELam)),
      (11, WBytes, submessage (appP EApp)),
      (12, WBytes, submessage (bindsP ELet)),
      (13, WBytes, submessage (bindsP ELetRec)),
      (14, WBytes, submessage caseP),
      (15, WBytes, submessage ctorExprP),
      (16, WBytes, submessage recordP),
      (17, WBytes, submessage updateP),
      (18, WBytes, submessage accessP),
      (19, WBytes, submessage arrayP),
      (20, WBytes, submessage primP),
      (21, WBytes, submessage (bindsP EJoin)),
      (22, WBytes, submessage jumpP),
      (23, WBytes, submessage tyLamP),
      (24, WBytes, submessage tyAppP),
      (25, WBytes, submessage (absP EWitLam)),
      (26, WBytes, submessage (appP EWitApp)),
      (27, WBytes, submessage crashP)
    ]

absP :: ([Binder] -> Expr -> Expr_) -> P Expr_
absP build =
  message "Abs" 2 $
    do
      binders <- rep "binders" 1 binderP
      body <- msg "body" 2 exprP
      pure (build binders body)

appP :: (Expr -> [Expr] -> Expr_) -> P Expr_
appP build =
  message "App" 2 $
    do
      fn <- msg "fn" 1 exprP
      args <- rep "args" 2 exprP
      pure (build fn args)

bindsP :: ([Bind] -> Expr -> Expr_) -> P Expr_
bindsP build =
  message "Binds" 2 $
    do
      binds <- rep "binds" 1 bindP
      body <- msg "body" 2 exprP
      pure (build binds body)

caseP :: P Expr_
caseP =
  message "ECase" 3 $
    do
      scrut <- msg "scrutinee" 1 exprP
      alts <- rep "alts" 2 altP
      fallback <- optMsg "fallback" 3 exprP
      pure (ECase scrut alts fallback)

ctorExprP :: P Expr_
ctorExprP =
  message "ECtor" 3 $
    do
      name <- qual "name" 1
      tag <- u32 "tag" 2
      args <- rep "args" 3 exprP
      pure (ECtor name (fromIntegral tag) args)

recordP :: P Expr_
recordP = message "ERecord" 1 (ERecord <$> rep "fields" 1 fieldExprP)

updateP :: P Expr_
updateP =
  message "EUpdate" 3 $
    do
      base <- msg "base" 1 exprP
      fields <- rep "fields" 2 fieldExprP
      inPlace <- bool_ "in_place" 3
      pure (EUpdate base fields (if inPlace then InPlace else Copy))

fieldExprP :: P (Field, Expr)
fieldExprP =
  message "FieldExpr" 2 $
    do
      field <- text "field" 1
      value <- msg "value" 2 exprP
      pure (field, value)

accessP :: P Expr_
accessP =
  message "EAccess" 2 $
    do
      base <- msg "base" 1 exprP
      field <- text "field" 2
      pure (EAccess base field)

arrayP :: P Expr_
arrayP = message "EArray" 1 (EArray <$> rep "items" 1 exprP)

primP :: P Expr_
primP =
  message "EPrim" 2 $
    do
      here <- offset
      code <- u32 "op" 1
      args <- rep "args" 2 exprP
      case Prim.primFromCode (fromIntegral code) of
        Nothing -> failAt here ("no such primitive: " ++ show code)
        Just op -> pure (EPrim op args)

jumpP :: P Expr_
jumpP =
  message "EJump" 2 $
    do
      j <- text "join" 1
      args <- rep "args" 2 exprP
      pure (EJump j args)

tyLamP :: P Expr_
tyLamP =
  message "ETyLam" 2 $
    do
      vars <- repText "vars" 1
      body <- msg "body" 2 exprP
      pure (ETyLam vars body)

tyAppP :: P Expr_
tyAppP =
  message "ETyApp" 2 $
    do
      fn <- msg "fn" 1 exprP
      args <- repType "args" 2
      pure (ETyApp fn args)

-- | The third well-formedness rule the schema cannot state: @todo@, where the
-- crash was written, and @message@, the expression it reports, are present
-- exactly when the kind is @CRASH_KIND_TODO@ (D335).
crashP :: P Expr_
crashP =
  message "Crash" 3 $
    do
      here <- offset
      code <- defaulted "kind" 1 WVarint (0 :: Word64) varint
      todo <- optText "todo" 2
      said <- optMsg "message" 3 exprP
      case (code, todo, said) of
        (0, Just place, Just message_) -> pure (ECrash (Todo place message_))
        (0, _, Nothing) -> failAt here "a Debug.todo crash has no message"
        (0, Nothing, Just _) -> failAt here "a Debug.todo crash does not say where it was written"
        (1, Nothing, Nothing) -> pure (ECrash IncompleteMatch)
        (2, Nothing, Nothing) -> pure (ECrash StackExhausted)
        (3, Nothing, Nothing) -> pure (ECrash Unreachable)
        (c, _, _) | c <= 3 -> failAt here "only a Debug.todo crash may carry a message"
        _ -> failAt here ("no such crash kind: " ++ show code)

binderP :: P Binder
binderP =
  message "Binder" 7 $
    do
      name <- text "name" 1
      t <- typ "type" 2
      s <- spanP 3
      pure (Binder name t s)

bindP :: P Bind
bindP =
  message "Bind" 2 $
    do
      binder <- msg "binder" 1 binderP
      value <- msg "value" 2 exprP
      pure (Bind binder value)

altP :: P Alt
altP =
  message "Alt" 2 $
    do
      pattern <- msg "pattern" 1 patternP
      body <- msg "body" 2 exprP
      pure (Alt pattern body)

-- PATTERNS

patternP :: P Pattern
patternP =
  message "Pattern" 7 $
    oneof
      "pattern"
      [ (1, WBytes, PVar <$> submessage binderP),
        (2, WBytes, submessage (message "Unit" 0 (pure PWild))),
        (3, WBytes, PLit <$> submessage literalP),
        (4, WBytes, submessage pctorP),
        (5, WBytes, submessage precordP),
        (6, WBytes, submessage parrayP),
        (7, WBytes, submessage pasP)
      ]

pctorP :: P Pattern
pctorP =
  message "PCtor" 3 $
    do
      name <- qual "name" 1
      tag <- u32 "tag" 2
      args <- rep "args" 3 patternP
      pure (PCtor name (fromIntegral tag) args)

precordP :: P Pattern
precordP = message "PRecord" 1 (PRecord <$> rep "fields" 1 fieldPatternP)

fieldPatternP :: P (Field, Pattern)
fieldPatternP =
  message "FieldPattern" 2 $
    do
      field <- text "field" 1
      p <- msg "pattern" 2 patternP
      pure (field, p)

parrayP :: P Pattern
parrayP =
  message "PArray" 2 $
    do
      items <- rep "items" 1 patternP
      tail_ <- optMsg "tail" 2 binderP
      pure (PArray items tail_)

pasP :: P Pattern
pasP =
  message "PAs" 2 $
    do
      binder <- msg "binder" 1 binderP
      inner <- msg "pattern" 2 patternP
      pure (PAs binder inner)

-- LITERALS

literalP :: P Literal
literalP =
  message "Literal" 10 $
    oneof
      "literal"
      [ (1, WVarint, LInt . unzigzag32 <$> varint32),
        (2, WVarint, LInt64 . unzigzag64 <$> varint),
        (3, WVarint, LUInt32 . fromIntegral <$> varint32),
        (4, WVarint, LUInt64 <$> varint),
        (5, WFixed64, LFloat <$> fixed64AsDouble),
        (6, WFixed32, LFloat32 <$> fixed32AsFloat),
        (7, WVarint, LChar . unzigzag32 <$> varint32),
        (8, WVarint, LString <$> indexText),
        (10, WVarint, bigInt =<< indexText)
        -- Tag 9 was `int_legacy` and is `reserved` in the schema. A file
        -- carrying one is refused rather than read: a pre-D2 `Int` literal is
        -- not a number this compiler has a type for (`docs/m1b-int.md` §I20).
      ]

-- | A `BigInt` literal's text: decimal digits with no leading zero, a minus
-- sign first when it is negative, and nothing else (Dgmk30). Any other text
-- is refused, so that one number has one spelling on the wire.
bigInt :: Utf8.Utf8 t -> P Literal
bigInt written =
  let chars = Utf8.toChars written
      digits = case chars of
        '-' : rest -> rest
        _ -> chars
      canonical =
        not (null digits)
          && all (\c -> c >= '0' && c <= '9') digits
          && (digits == "0" || take 1 digits /= "0")
          && chars /= "-0"
   in if canonical
        then pure (LBigInt (read chars))
        else failP ("a BigInt literal is decimal digits, and this is " ++ show chars)

fixed64AsDouble :: P Double
fixed64AsDouble = wordToDouble <$> fixed64

fixed32AsFloat :: P Float
fixed32AsFloat = wordToFloat <$> fixed32

fixed64 :: P Word64
fixed64 =
  do
    raw <- takeBytes 8
    pure (foldr (\i acc -> (acc `shiftL` 8) .|. fromIntegral (BS.index raw i)) 0 [0 .. 7])

fixed32 :: P Word32
fixed32 =
  do
    raw <- takeBytes 4
    pure (foldr (\i acc -> (acc `shiftL` 8) .|. fromIntegral (BS.index raw i)) 0 [0 .. 3])

-- | Reinterpretation, not conversion: the bytes are IEEE 754 and both sides
-- have to see the same ones, including @-0.0@.
wordToDouble :: Word64 -> Double
wordToDouble = castWord64ToDouble

wordToFloat :: Word32 -> Float
wordToFloat = castWord32ToFloat
