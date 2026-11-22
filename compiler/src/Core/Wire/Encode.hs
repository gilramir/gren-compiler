{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE NoPolyKinds #-}
{-# OPTIONS_GHC -Wall #-}

-- | Core to bytes, against @schema/geng/core/v7.proto@.
--
-- Read this beside the schema; each function below is one message, in the
-- schema's order, and each field is one line in the schema's tag order. That
-- correspondence is the whole review strategy — D88 puts the codec in our hands
-- precisely so that it can be checked by eye against the definition of record,
-- and @harness/wire.py@ decodes what this writes using the schema alone.
--
-- __The profile is a property of the code and not of a configuration__ (C10):
--
--   * fields are written in ascending tag order, because they are written in
--     source order and the source is in tag order;
--   * varints are minimal, because 'varint' emits the minimal form and there is
--     no other;
--   * an implicit-presence field holding its default is skipped ('u32', 'bool_',
--     'enum_', 'text'), while an @optional@ field is written exactly when the
--     'Maybe' is 'Just' and a @oneof@ member is written whenever it is selected;
--   * there are no @map@ fields — 'Core.AST.FileTable' is written as
--     @repeated FileEntry@ in key order, which 'Map.toAscList' already is;
--   * there is nothing to preserve from a previous version, so nothing does.
--
-- __Sizes are arithmetic, not a second pass.__ 'Enc' carries the byte count
-- beside the builder, so a length-delimited submessage knows its own length
-- without being rendered and measured. A naive encoder renders every nesting
-- level once per level, which for a Core expression tree is depth-many copies of
-- the whole subtree.
module Core.Wire.Encode
  ( Enc,
    run,
    moduleEnc,
    programEnc,
  )
where

import Core.AST
import Core.Prim qualified as Prim
import Core.Target qualified as Target
import Core.Whole qualified as Whole
import Core.Wire.Protobuf
import Data.Bits (shiftR, (.&.))
import Data.ByteString.Builder qualified as B
import Data.Coerce qualified as Coerce
import Data.Int (Int32, Int64)
import Data.List qualified as List
import Data.Map qualified as Map
import Data.Name qualified as Name
import Data.Set qualified as Set
import Data.Utf8 qualified as Utf8
import Data.Word (Word32, Word64)
import Gren.ModuleName qualified as ModuleName
import Gren.Package qualified as Pkg

-- THE ENCODING MONOID

-- | Every string in a module, as one type.
--
-- 'Utf8.Utf8'\'s phantom parameter keeps 'Data.Name.Name', a package
-- identifier and 'Core.AST.Text' apart in the compiler, which is the point of
-- it — @Core.AST@\'s header explains why putting undecoded JavaScript source in
-- the last of those has to be a type error. The table does not care: they are
-- all UTF-8 bytes and the representation is identical, so a coercion is the
-- whole of the conversion.
data WIRE_STRING

type Str = Utf8.Utf8 WIRE_STRING

str :: Utf8.Utf8 t -> Str
str = Coerce.coerce

-- | The module's string table, or the pass that is still collecting it (D92).
--
-- The encoder runs twice over the same 'Enc': once 'Collecting', where only the
-- strings it reports are read, and once 'Resolved', where only the bytes are.
-- Two passes rather than a separate collecting traversal, because a separate
-- traversal is a second exhaustive walk of @Core.AST@ that can drift from this
-- one — and drift here is a string missing from the table, which is a crash at
-- encode time or, worse, a table that a second frontend would not reproduce.
data Table
  = Collecting
  | Resolved !(Map.Map Str Int) !(Map.Map QualName Int) !(Map.Map Tall Int)

-- | Bytes and how many of them there are — or the strings they would need, or
-- the reasons there are none.
--
-- The failure case is now only ever an internal invariant — a name or a type
-- that is not in its table. It existed for D91's rule, which was that an
-- unbounded 'LIntLegacy' might not fit the wire format's @sint64@; D2's flag
-- day deleted that constructor and D63's range check refuses such a literal in
-- the frontend, so no program reaches the encoder with one
-- (@docs\/m1b-int.md@ §I20). Accumulating the messages rather than stopping at
-- the first is kept: it costs nothing and the two remaining producers are the
-- kind of bug one wants all of.
--
-- What the collecting pass reports is sets, not lists (D686, @m3-sweep.md@
-- §SW40). Every table is built from a set anyway, and a list joined with @++@
-- copied everything under an expression once for each expression above it, so
-- an @else if@ chain or an operator chain n long cost n² in this one function.
data Piece
  = Piece !Int B.Builder !(Set.Set Str) !(Set.Set QualName) !(Set.Set Tall)
  | Bad [String]

instance Semigroup Piece where
  Bad a <> Bad b = Bad (a ++ b)
  Bad a <> _ = Bad a
  _ <> Bad b = Bad b
  Piece n1 b1 s1 q1 t1 <> Piece n2 b2 s2 q2 t2 =
    Piece (n1 + n2) (b1 <> b2) (Set.union s1 s2) (Set.union q1 q2) (Set.union t1 t2)

instance Monoid Piece where
  mempty = Piece 0 mempty Set.empty Set.empty Set.empty

-- | What an encoder reads: the module's tables, and where it is.
--
-- The tables are D92\'s, D93\'s and D94\'s. '_enclosing' is D95\'s and is a
-- different kind of thing: every table is a property of the module\'s
-- /content/, and the enclosing span is the first thing this format writes whose
-- meaning depends on __where in the message tree the field sits__. It is still
-- not a property of a /traversal/ — only 'Expr' and 'Binder' carry a span and a
-- 'Binder' has no submessage under it, so "the innermost 'Expr' this sits
-- inside" is the same node whatever order a frontend walks in, which is what
-- C6 asks of anything a second frontend has to reproduce.
data Env = Env
  { _table :: !Table,
    _enclosing :: !(Maybe Span)
  }

newtype Enc = Enc {runEnc :: Env -> Piece}

instance Semigroup Enc where
  Enc f <> Enc g = Enc (\e -> f e <> g e)

instance Monoid Enc where
  mempty = Enc (const mempty)

lift :: Piece -> Enc
lift = Enc . const

-- | Encode @what@ with @sp@ as the enclosing span (D95).
--
-- 'exprEnc' is the only caller: an 'Expr' is the enclosing span of everything
-- under it, and a 'Binder' encloses nothing.
within :: Span -> Enc -> Enc
within sp (Enc f) = Enc (\e -> f e {_enclosing = Just sp})

-- | The three coordinates of the enclosing span that a span is written against
-- — its start row, its start column and its /end/ column — or the origin for a
-- span that has no enclosing one, a top-level binding\'s value or a method
-- body. Writing those against zero is what makes them absolute, and it is one
-- rule rather than two.
enclosingBases :: Env -> (Word32, Word32, Word32)
enclosingBases env =
  case _enclosing env of
    Nothing -> (0, 0, 0)
    Just (Span _ startRow startCol _ endCol) -> (startRow, startCol, endCol)

-- | The bytes, or what stopped them.
--
-- Both passes are here, and the order is forced: the table has to be known
-- before an index can be written, and it cannot be known before the module has
-- been walked.
run :: Enc -> Either [String] B.Builder
run enc =
  case runEnc enc (Env Collecting Nothing) of
    Bad problems -> Left problems
    Piece _ _ strings0 quals0 roots ->
      case closeTypes roots of
        Left problems -> Left problems
        Right (types, typeStrings, typeQuals) ->
          let stringTbl = Map.fromDistinctAscList (zip (Set.toAscList (Set.union strings0 typeStrings)) [1 ..])
              qualTbl = Map.fromList (zip (List.sortBy qualOrder (Set.toList (Set.union quals0 typeQuals))) [1 ..])
              typeTbl = buildTypes stringTbl qualTbl (Set.toList types)
           in case runEnc enc (Env (Resolved stringTbl qualTbl typeTbl) Nothing) of
                Bad problems -> Left problems
                Piece _ builder _ _ _ -> Right builder

-- | Every type inside the ones a module names, and the strings and qualified
-- names those mention, each distinct type walked once (D686).
--
-- The collecting pass reports a type and not what is inside it, since a
-- module's expressions name the same few types thousands of times over: walking
-- each occurrence made the pass cost the sum of their sizes, n² for an update
-- of an n-field record and n³ for a type n deep. Running 'typeEnc' collecting
-- reports a type's children, because it writes each through 'typ' or
-- 'repType', and a child already in the set has had its own children found.
closeTypes :: Set.Set Tall -> Either [String] (Set.Set Tall, Set.Set Str, Set.Set QualName)
closeTypes roots = go (Set.toList roots) roots Set.empty Set.empty
  where
    go [] seen strings quals = Right (seen, strings, quals)
    go (Tall _ t : rest) seen strings quals =
      case runEnc (typeEnc t) (Env Collecting Nothing) of
        Bad problems -> Left problems
        Piece _ _ strings' quals' children ->
          let new = Set.difference children seen
           in go (Set.toList new ++ rest) (Set.union seen new) (Set.union strings strings') (Set.union quals quals')

-- | The order D93 states, and it is __not__ the derived one.
--
-- @Ord QualName@ compares '_qnHome' first, and @Ord ModuleName.Canonical@
-- compares the /module/ before the /package/ — so the derived order is
-- (module, package, name), which is a perfectly good total order and a
-- surprising thing for a second frontend to have to reproduce. C6's whole
-- discipline is that an order which is not written down is a dependency on a
-- container's implementation, and this is that hazard in its purest form: the
-- instance is right there, it works, and reading it is the only way to find out
-- what it does.
--
-- Strings got away with the derived instance because @Ord (Utf8 t)@ /is/ UTF-8
-- byte order — checked, not assumed. This one does not, so it is written out.
qualOrder :: QualName -> QualName -> Ordering
qualOrder (QualName (ModuleName.Canonical p1 m1) n1) (QualName (ModuleName.Canonical p2 m2) n2) =
  compare (Pkg.toUtf8 p1 :: Str) (Pkg.toUtf8 p2)
    <> compare (str m1) (str m2)
    <> compare (str n1) (str n2)

-- | The type table's order, D94's, and the reason it is built one height at a
-- time.
--
-- __By height, then by content: the constructor's tag, then the member's fields
-- left to right, each list compared by its length and then element by element,
-- and every leaf compared as its index in the table it points into.__
--
-- Height first is not a preference, it is what hash-consing needs. A type is
-- taller than every type inside it, so ordering by height puts each entry after
-- everything it references — which is what lets the reader resolve an entry the
-- moment it has read it, and makes a forward reference a hard error rather than
-- a second pass. Within one height, every child already has an index, so the
-- rest of the key is integers and 'typeSortKey' can build it without recursing.
--
-- __Comparing a leaf by its index is still an order stated over the content__,
-- which is what D93 said a sort rule has to be. Index order in the string table
-- /is/ UTF-8 byte order and index order in the name table /is/
-- (author, project, module, name), because each of those tables is itself
-- sorted by its content. The indirection buys the shorter key and costs nothing
-- a second frontend has to know beyond the two orders it already knows.
--
-- The key is injective, which is what stops the sort below leaking the order
-- @Set.toList@ happened to produce: the tag says which constructor, the counted
-- lists say where each field ends, and an index determines its entry, so two
-- types with the same key are the same type.
buildTypes :: Map.Map Str Int -> Map.Map QualName Int -> [Tall] -> Map.Map Tall Int
buildTypes strings quals types =
  List.foldl' assign Map.empty (Map.elems byHeight)
  where
    byHeight :: Map.Map Int [Tall]
    byHeight = Map.fromListWith (++) [(h, [k]) | k@(Tall h _) <- Set.toList (Set.fromList types)]

    assign table group =
      List.foldl'
        (\m (i, k) -> Map.insert k i m)
        table
        (zip [Map.size table + 1 ..] (List.sortOn (\(Tall _ t) -> typeSortKey strings quals table t) group))

-- | A type and its height, which is the order every set and table of types in
-- this module keeps (D690, @m3-sweep.md@ §SW40).
--
-- Ordered by height and then by the type's id (D743, §SW44): equal types are
-- one interned value, so two types are compared in two integers, where the
-- derived order compared them until they differed, a whole record's fields or
-- a whole type's depth. An id differs from run to run, and no order these
-- sets keep reaches the bytes: 'buildTypes' sorts each height by D94's key,
-- and 'closeTypes' only gathers.
data Tall = Tall !Int Type

instance Eq Tall where
  Tall _ a == Tall _ b = a == b

instance Ord Tall where
  compare (Tall h1 a) (Tall h2 b) = compare h1 h2 <> compare (typeId a) (typeId b)

tall :: Type -> Tall
tall t = Tall (typeHeight t) t

-- | The rest of 'buildTypes'\' key, over a table that already holds every type
-- shorter than this one.
typeSortKey :: Map.Map Str Int -> Map.Map QualName Int -> Map.Map Tall Int -> Type -> [Int]
typeSortKey strings quals table = keyOf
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

    strIx s = fromIntegral (indexOf strings (str s))
    qualIx q = Map.findWithDefault 0 q quals
    typeIx t = Map.findWithDefault 0 (tall t) table

-- PRIMITIVES

varintP :: Word64 -> Piece
varintP n = Piece (varintSize n) (go n) Set.empty Set.empty Set.empty
  where
    go w =
      if w < 0x80
        then B.word8 (fromIntegral w)
        else B.word8 (fromIntegral (w .&. 0x7f) + 0x80) <> go (w `shiftR` 7)

keyP :: Word32 -> WireType -> Piece
keyP tag wire = varintP (tagKey tag wire)

varint :: Word64 -> Enc
varint = lift . varintP

key :: Word32 -> WireType -> Enc
key tag wire = lift (keyP tag wire)

bytes :: Int -> B.Builder -> Enc
bytes n b = lift (Piece n b Set.empty Set.empty Set.empty)

-- FIELDS
--
-- One function per shape a field can have. The name says what the schema says:
-- `u32` is an implicit-presence `uint32` and skips zero; `optMsg` is an
-- `optional` message and writes exactly when it is `Just`; `oneofText` is a
-- `oneof` member and writes even when its index is zero.

-- | @uint32@, implicit presence.
u32 :: Word32 -> Word32 -> Enc
u32 _ 0 = mempty
u32 tag n = key tag WVarint <> varint (fromIntegral n)

-- | @sint32@, implicit presence. Zigzag, and a zero delta is absent — which is
-- the whole of what D95 buys, since 91.6% of @span_end_row@ and 75.3% of
-- @span_start_row@ are zero.
s32 :: Word32 -> Int32 -> Enc
s32 _ 0 = mempty
s32 tag n = key tag WVarint <> varint (zigzag32 n)

-- | @bool@, implicit presence.
bool_ :: Word32 -> Bool -> Enc
bool_ _ False = mempty
bool_ tag True = key tag WVarint <> varint 1

-- | An enum, implicit presence. Code 0 is the default and is skipped.
enum_ :: Word32 -> Word32 -> Enc
enum_ _ 0 = mempty
enum_ tag code = key tag WVarint <> varint (fromIntegral code)

-- STRINGS
--
-- D92: a string is a 1-based index into the module's table, and 0 is the empty
-- string. One-based is what keeps rule 5 saying what it said in version 1 --
-- an omitted implicit-presence field reads back as 0, which is the empty
-- string, which is what an omitted `string` used to mean.

-- | The index of a string, given the table. Zero for the empty string, which is
-- never a table entry.
indexOf :: Map.Map Str Int -> Str -> Word32
indexOf table s
  | Utf8.size s == 0 = 0
  | otherwise =
      case Map.lookup s table of
        Just i -> fromIntegral i
        Nothing ->
          -- Unreachable: the collecting pass and the resolving pass are the
          -- same 'Enc' run twice, so every string the second one asks for is
          -- one the first one reported.
          error ("Core.Wire.Encode: " ++ show (Utf8.toChars s) ++ " is not in the string table")

-- | Collect a string on the first pass, and do @what@ with its index on the
-- second.
withIndex :: Utf8.Utf8 t -> (Word32 -> Enc) -> Enc
withIndex s0 what =
  let s = str s0
   in Enc $ \env ->
        case _table env of
          Collecting ->
            case runEnc (what 0) env of
              Bad problems -> Bad problems
              Piece _ _ more quals types ->
                Piece 0 mempty (if Utf8.size s == 0 then more else Set.insert s more) quals types
          Resolved m _ _ -> runEnc (what (indexOf m s)) env

-- QUALIFIED NAMES
--
-- D93: a `QualName` is a 1-based index into the module's name table, and 0 is
-- absent. Version 2 had already made its strings indices; what was left at every
-- occurrence was the *shape* -- a nested message with a key, a length and three
-- varints -- and that is what this removes.

-- | Collect a qualified name on the first pass, and do @what@ with its index on
-- the second.
withQual :: QualName -> (Word32 -> Enc) -> Enc
withQual q what =
  Enc $ \env ->
    case _table env of
      Collecting ->
        case runEnc (what 0) env of
          Bad problems -> Bad problems
          Piece _ _ strings more types ->
            Piece 0 mempty (Set.union (Set.fromList (qualStrings q)) strings) (Set.insert q more) types
      Resolved _ m _ ->
        case Map.lookup q m of
          Just i -> runEnc (what (fromIntegral i)) env
          Nothing ->
            -- Unreachable, for 'indexOf'\'s reason: one 'Enc', run twice.
            Bad ["Core.Wire.Encode: a qualified name is not in the name table"]

-- | The three strings a qualified name is made of.
--
-- 'withQual' has to report these as well as the name itself, and forgetting to
-- was the one bug this change had: the name table's entries index into the
-- __string__ table, so a qualified name that is only ever seen as an index
-- still puts three strings in the table it indexes into. The two tables are not
-- independent, and the collecting pass is where that shows.
qualStrings :: QualName -> [Str]
qualStrings (QualName (ModuleName.Canonical package modul) name) =
  filter (\s -> Utf8.size s > 0) [Pkg.toUtf8 package, str modul, str name]

-- | A qualified-name field. Every one of them is required where it appears, so
-- there is no index 0 to write and rule 5 has nothing to skip.
qual :: Word32 -> QualName -> Enc
qual tag q = withQual q (u32 tag)

-- | @repeated uint32@ of qualified names, packed like 'repText'.
repQual :: Word32 -> [QualName] -> Enc
repQual _ [] = mempty
repQual tag qs = go qs mempty
  where
    go [] acc = key tag WBytes <> packedRun acc
    go (q : rest) acc = withQual q (\i -> go rest (acc <> varint (fromIntegral i)))

-- TYPES
--
-- D94: a `Type` is a 1-based index into the module's type table, and the table
-- is hash-consed -- a type nested inside another is an index into the same
-- table rather than bytes inside its parent's entry. Version 3 had already made
-- a `TCon`'s head one varint; what was left was that 83,566 type occurrences in
-- the corpus were 4,084 distinct types, each written out at every occurrence.

-- | Collect a type on the first pass, and do @what@ with its index on the
-- second.
--
-- The collecting side reports @t@ alone, and 'closeTypes' finds what is inside
-- it once the pass is over: every type inside @t@, along with every string and
-- qualified name any of them mentions. That is D93's bug in its deeper form — a
-- table's entries index into the tables before it — and the fix is the same
-- shape: whatever the entry would write, the collecting pass has to have
-- reported, here by way of 'closeTypes' (D686).
withType :: Type -> (Word32 -> Enc) -> Enc
withType t what =
  Enc $ \env ->
    case _table env of
      Collecting ->
        case runEnc (what 0) env of
          Bad problems -> Bad problems
          Piece _ _ strings quals more -> Piece 0 mempty strings quals (Set.insert (tall t) more)
      Resolved _ _ m ->
        case Map.lookup (tall t) m of
          Just i -> runEnc (what (fromIntegral i)) env
          Nothing ->
            -- Unreachable, for 'indexOf'\'s reason: one 'Enc', run twice.
            Bad ["Core.Wire.Encode: a type is not in the type table"]

-- | A type field. Every one of them is required where it appears, so there is
-- no index 0 to write and rule 5 has nothing to skip.
typ :: Word32 -> Type -> Enc
typ tag t = withType t (u32 tag)

-- | @repeated uint32@ of types, packed like 'repText'.
repType :: Word32 -> [Type] -> Enc
repType _ [] = mempty
repType tag ts = go ts mempty
  where
    go [] acc = key tag WBytes <> packedRun acc
    go (t : rest) acc = withType t (\i -> go rest (acc <> varint (fromIntegral i)))

-- | A @string@ written out rather than interned, implicit presence: the empty
-- string is omitted. Only @Program@ has such fields — every string in a
-- @Module@ is an index into its table (D92) — so this is the version-1 shape
-- of a string field, kept for a message that has no table.
plainText :: Word32 -> Utf8.Utf8 t -> Enc
plainText tag s
  | Utf8.size s == 0 = mempty
  | otherwise =
      let n = Utf8.size s
       in key tag WBytes <> varint (fromIntegral n) <> bytes n (Utf8.toBuilder s)

-- | A string field, implicit presence: index 0 is omitted, exactly as an empty
-- string was in version 1.
text :: Word32 -> Utf8.Utf8 t -> Enc
text tag s = withIndex s (u32 tag)

-- | A @oneof@ member: written whenever selected, index 0 or not.
oneofText :: Word32 -> Utf8.Utf8 t -> Enc
oneofText tag s = withIndex s (\i -> key tag WVarint <> varint (fromIntegral i))

-- | An @optional@ string: explicit presence, so a 'Just' of the empty string is
-- still written, as index 0.
optText :: Word32 -> Maybe (Utf8.Utf8 t) -> Enc
optText _ Nothing = mempty
optText tag (Just s) = withIndex s (\i -> key tag WVarint <> varint (fromIntegral i))

-- | @repeated uint32@, and rule 3\'s first instance in this schema: a repeated
-- numeric scalar is always packed, so this is one length-delimited run of
-- varints and not one record each. An empty list is omitted entirely.
repText :: Word32 -> [Utf8.Utf8 t] -> Enc
repText _ [] = mempty
repText tag ss = go ss mempty
  where
    go [] acc = key tag WBytes <> packedRun acc
    go (s : rest) acc = withIndex s (\i -> go rest (acc <> varint (fromIntegral i)))

-- | A packed payload: its own length, then the varints.
packedRun :: Enc -> Enc
packedRun inner =
  Enc $ \env ->
    case runEnc inner env of
      Bad problems -> Bad problems
      Piece n b more quals types ->
        runEnc (varint (fromIntegral n)) env <> Piece n b more quals types

-- | The table itself, written at tag 1 so that rule 1 puts it on the wire ahead
-- of everything that indexes into it.
stringTable :: Enc
stringTable =
  Enc $ \env ->
    case _table env of
      Collecting -> mempty
      Resolved m _ _ -> runEnc (foldMap rawText (Map.keys m)) env
  where
    rawText s =
      let n = Utf8.size s
       in key 1 WBytes <> varint (fromIntegral n) <> bytes n (Utf8.toBuilder s)

-- | The name table at tag 2, in 'qualOrder'. Its entries index into the string
-- table, which is why that one is tag 1.
qualTable :: Enc
qualTable =
  Enc $ \env ->
    case _table env of
      Collecting -> mempty
      Resolved _ m _ ->
        runEnc
          (foldMap (msg 2 . rawQual) (List.sortBy qualOrder (Map.keys m)))
          env
  where
    rawQual (QualName home name) = msg 1 (moduleNameEnc home) <> text 2 name

-- | The type table at tag 3, in the order 'buildTypes' assigned. Its entries
-- index into both tables before it and into itself, which is why it is last of
-- the three.
typeTable :: Enc
typeTable =
  Enc $ \env ->
    case _table env of
      Collecting -> mempty
      Resolved _ _ m ->
        runEnc (foldMap (\(Tall _ t) -> msg 3 (typeEnc t)) (map fst (List.sortOn snd (Map.toList m)))) env

-- MESSAGES

-- | A submessage: always written, because a message field has explicit presence.
msg :: Word32 -> Enc -> Enc
msg tag inner =
  Enc $ \env ->
    case runEnc inner env of
      Bad problems -> Bad problems
      Piece n b more quals types ->
        runEnc (key tag WBytes <> varint (fromIntegral n)) env <> Piece n b more quals types

-- | An @optional@ submessage.
optMsg :: Word32 -> (a -> Enc) -> Maybe a -> Enc
optMsg _ _ Nothing = mempty
optMsg tag f (Just a) = msg tag (f a)

-- | @repeated@ of a message type. Records with one tag, in list order — which
-- is C14\'s order for a binding list, and the schema\'s stated order elsewhere.
rep :: Word32 -> (a -> Enc) -> [a] -> Enc
rep tag f = foldMap (msg tag . f)

-- | A @oneof@ member of message type, and the shape @Unit@ takes: a tag and a
-- zero length, which is how a nullary constructor is spelled.
unit :: Word32 -> Enc
unit tag = msg tag mempty

-- NAMES

moduleNameEnc :: ModuleName.Canonical -> Enc
moduleNameEnc (ModuleName.Canonical package modul) =
  text 3 modul
    <> text 4 (Pkg.toUtf8 package :: Str)

-- SPANS

-- | A span, as the five fields it became in version 5, at five consecutive tags
-- (D95).
--
-- The tag is the first of the five because the two carriers put them in
-- different places: an 'Expr' has its type at tag 1 and so spans tags 2 to 6, a
-- 'Binder' has a name and a type and so spans tags 3 to 7. Both are __below__
-- the fields that hold children, which is what lets a reader have the enclosing
-- span in hand before anything needs it.
--
-- @file@ stays absolute: it is an index into 'Core.AST.FileTable' and not a
-- position, so there is nothing for it to be relative to. Each of the other
-- four is written against __whatever predicts it best__, which the corpus was
-- asked and which is not the same answer for rows as for columns:
--
--   * the start, against the enclosing span's start — 75.3% of rows and 26.3%
--     of columns are then zero;
--   * @end_row@, against __this span's own start row__, because 91.6% of spans
--     begin and end on one row and only 74.1% end on the row the enclosing span
--     ends on;
--   * @end_col@, against the __enclosing span's end column__, because a span's
--     width in columns is almost never zero (0.3%) and 29.0% of spans end in
--     the column the enclosing span ends in — a last argument, a last field, a
--     body that runs to the end of the thing containing it.
--
-- 'enclosingBases' is what makes the outermost span in a module a special case
-- of the ordinary rule rather than a second one.
spanEnc :: Word32 -> Span -> Enc
spanEnc tag (Span (FileId file) sr sc er ec) =
  Enc $ \env ->
    let (prow, pcol, pend) = enclosingBases env
     in runEnc
          ( u32 tag (fromIntegral file)
              <> s32 (tag + 1) (delta sr prow)
              <> s32 (tag + 2) (delta sc pcol)
              <> s32 (tag + 3) (delta er sr)
              <> s32 (tag + 4) (delta ec pend)
          )
          env
  where
    delta :: Word32 -> Word32 -> Int32
    delta a b = fromIntegral a - fromIntegral b

fileEntryEnc :: (FileId, ModuleName.Canonical) -> Enc
fileEntryEnc (FileId i, home) =
  u32 1 (fromIntegral i)
    <> msg 2 (moduleNameEnc home)

-- TYPES

typeEnc :: Type -> Enc
typeEnc t =
  case t of
    TVar n -> oneofText 1 n
    TCon name args -> msg 2 (qual 1 name <> repType 2 args)
    TFun args result -> msg 3 (repType 1 args <> typ 2 result)
    TRecord fields row ->
      msg 4 (rep 1 fieldTypeEnc fields <> optText 2 row <> maybe mempty (qual 3) (recordAlias t))
    TForall vars constraints body ->
      msg 5 (repText 1 vars <> rep 2 constraintEnc constraints <> typ 3 body)

fieldTypeEnc :: (Field, Type) -> Enc
fieldTypeEnc (field, t) = text 1 field <> typ 2 t

constraintEnc :: Constraint -> Enc
constraintEnc (CClass cls t) = qual 1 cls <> typ 2 t

-- DECLARATIONS

dataDeclEnc :: DataDecl -> Enc
dataDeclEnc (DataDecl name params transparency ctors classes affine) =
  qual 1 name
    <> repText 2 params
    <> enum_ 3 (transparencyCode transparency)
    <> rep 4 ctorEnc ctors
    <> repQual 5 classes
    <> bool_ 6 affine

ctorEnc :: Ctor -> Enc
ctorEnc (Ctor name tag fields refinement elements doc) =
  qual 1 name
    <> u32 2 (fromIntegral tag)
    <> repType 3 fields
    <> optMsg 4 namedEnc refinement
    <> optText 5 doc
    <> rep 6 namedEnc elements

-- | C10 and §B10: an enum's wire codes come from a table in the source, so that
-- reordering a data declaration cannot silently reinterpret a serialized
-- module. Append only, exactly as "Core.Prim"'s @allPrims@ is.
transparencyCode :: Transparency -> Word32
transparencyCode Transparent = 0
transparencyCode Abstract = 1

opennessCode :: Openness -> Word32
opennessCode Open = 0
opennessCode Closed = 1

originCode :: Origin -> Word32
originCode Derived = 0
originCode Written = 1

classDeclEnc :: ClassDecl -> Enc
classDeclEnc (ClassDecl name param openness methods) =
  qual 1 name
    <> text 2 param
    <> enum_ 3 (opennessCode openness)
    <> rep 4 methodSigEnc methods

methodSigEnc :: (Name.Name, Type) -> Enc
methodSigEnc (name, t) = text 1 name <> typ 2 t

instanceDeclEnc :: InstanceDecl -> Enc
instanceDeclEnc (InstanceDecl cls head_ origin methods) =
  qual 1 cls
    <> typ 2 head_
    <> enum_ 3 (originCode origin)
    <> rep 4 methodImplEnc methods

methodImplEnc :: (Name.Name, Expr) -> Enc
methodImplEnc (name, body) = text 1 name <> msg 2 (exprEnc body)

-- MODULE

moduleEnc :: Module -> Enc
moduleEnc m =
  stringTable
    <> qualTable
    <> typeTable
    <> msg 4 (moduleNameEnc (_moduleName m))
    <> rep 5 fileEntryEnc (Map.toAscList (_moduleFiles m))
    <> rep 6 dataDeclEnc (_moduleData m)
    <> rep 7 classDeclEnc (_moduleClasses m)
    <> rep 8 instanceDeclEnc (_moduleInstances m)
    <> rep 9 bindEnc (_moduleDefs m)
    <> rep 10 recGroupEnc (_moduleDefsRec m)
    <> repQual 11 (_moduleExports m)
    <> optMsg 14 mainEnc (_moduleMain m)
    <> rep 15 externEnc (_moduleExterns m)
    <> repQual 16 (_moduleInline m)
    <> rep 17 aliasEnc (_moduleAliases m)
    <> rep 18 signatureEnc (_moduleSignatures m)
    <> rep 19 binderEnc (_moduleTyped m)
    <> repQual 20 (_moduleMeasures m)
    <> rep 21 meantEnc (_moduleMeant m)
    <> repQual 22 (_moduleCandidates m)

-- | A @meant@ mark (geng-lang @m4-refine-t1.md@ TO23): its reason, then its
-- span, absolute, as nothing here is inside an 'Expr'.
meantEnc :: Meant -> Enc
meantEnc (Meant reason s) =
  qual 1 reason
    <> spanEnc 2 s

-- | A signature that names an argument or its result (D824): the
-- definition's binder, then each name. Nothing here is inside an 'Expr', so
-- every span under it is absolute, as a top-level binder's is (D95).
signatureEnc :: Signature -> Enc
signatureEnc (Signature b nameds) =
  msg 1 (binderEnc b)
    <> rep 2 namedEnc nameds

namedEnc :: Named -> Enc
namedEnc (Named path b predicate source taken) =
  let (inner, element, isKey) =
        case reverse path of
          StepElement : rest -> (reverse rest, True, False)
          StepKey : rest -> (reverse rest, False, True)
          _ -> (path, False, False)
      -- the field steps after the positional ones (§WR61, Dgmk40)
      position = takeWhile (not . isField) inner
      fields = [f | StepField f <- dropWhile (not . isField) inner]
      isField st = case st of StepField _ -> True; _ -> False
   in repU32 1 (map stepCode position)
        <> msg 2 (binderEnc b)
        <> optMsg 3 exprEnc predicate
        <> text 4 source
        <> bool_ 5 taken
        <> bool_ 6 element
        <> bool_ 7 isKey
        <> repText 8 fields

-- | A path's step: the result is 0 and argument @i@ is @i + 1@. An element is
-- 'Named''s field 6 rather than a step of its own (geng-lang
-- @m4-refine-wrap.md@ §WR30, Dgmk26), and a @Dict@'s key its field 7 (§WR46,
-- Dgmk35); each is only ever last.
stepCode :: Step -> Word32
stepCode st =
  case st of
    StepResult -> 0
    StepArg i -> fromIntegral i + 1
    StepElement -> error "Core.Wire.Encode: an element step that is not a name's last"
    StepKey -> error "Core.Wire.Encode: a key step that is not a name's last"
    StepField _ -> error "Core.Wire.Encode: a field step before a positional one"

-- | @repeated uint32@ of plain numbers, packed (rule 3).
repU32 :: Word32 -> [Word32] -> Enc
repU32 _ [] = mempty
repU32 tag ns = key tag WBytes <> packedRun (mconcat (map (varint . fromIntegral) ns))

aliasEnc :: Alias -> Enc
aliasEnc (Alias name params tipe invariant elements) =
  qual 1 name
    <> repText 2 params
    <> typ 3 tipe
    <> optMsg 4 namedEnc invariant
    <> rep 5 fieldElementEnc elements

-- | An element a record alias's field names (§WR32, Dgmk28).
fieldElementEnc :: FieldElement -> Enc
fieldElementEnc (FieldElement field record named) =
  text 1 field
    <> text 2 record
    <> msg 3 (namedEnc named)

recGroupEnc :: [QualName] -> Enc
recGroupEnc names = repQual 1 names

-- THE PROGRAM

-- | The whole-program message (D378). It indexes into no table, so 'run' emits
-- the three tables empty — which is three absent repeated fields and no bytes.
programEnc :: Whole.Program -> Enc
programEnc (Whole.Program roots target mode runtime) =
  rep 1 rootEnc roots
    <> enum_ 2 (targetCode target)
    <> enum_ 3 (modeCode mode)
    <> enum_ 4 (runtimeCode runtime)

rootEnc :: Whole.Root -> Enc
rootEnc (Whole.Root (ModuleName.Canonical package modul) name) =
  plainText 1 (Pkg.toUtf8 package :: Str)
    <> plainText 2 modul
    <> plainText 3 name

-- | The schema's @Target@ codes. Written out rather than taken from
-- 'fromEnum', which is what 'externImplEnc' does for a language: the codes are
-- an append-only table in the schema, and a constructor reordered in
-- "Core.Target" must not reinterpret a file.
targetCode :: Target.Target -> Word32
targetCode target =
  case target of
    Target.Beam -> 0
    Target.Js -> 1
    Target.Native -> 2
    Target.Wasm -> 3

modeCode :: Whole.Mode -> Word32
modeCode mode =
  case mode of
    Whole.Dev -> 0
    Whole.Prod -> 1

runtimeCode :: Whole.Runtime -> Word32
runtimeCode runtime =
  case runtime of
    Whole.Common -> 0
    Whole.Browser -> 1
    Whole.Node -> 2
    Whole.Host -> 3

mainEnc :: Main -> Enc
mainEnc main_ =
  case main_ of
    MainTask -> enum_ 1 3

-- | D196. Every field implicit or packed, so a JavaScript extern (code 0) that
-- is not pure and has no body writes only its binder and its names.
externEnc :: Extern -> Enc
externEnc (Extern binder impls isPure hasBody) =
  msg 1 (binderEnc binder)
    <> rep 2 externImplEnc impls
    <> bool_ 3 isPure
    <> bool_ 4 hasBody

externImplEnc :: ExternImpl -> Enc
externImplEnc (ExternImpl language names) =
  enum_ 1 (fromIntegral (fromEnum language))
    <> repText 2 names

-- EXPRESSIONS

exprEnc :: Expr -> Enc
exprEnc (Expr node t s) =
  typ 1 t
    <> spanEnc 2 s
    <> within s (nodeEnc node)

-- | The @oneof@, at tags 7 to 27: D95 inlined a span into 'Expr' and every
-- member moved up by four to make room for it.
nodeEnc :: Expr_ -> Enc
nodeEnc node =
  case node of
    EVar n -> oneofText 7 n
    EGlobal q -> withQual q (\i -> key 8 WVarint <> varint (fromIntegral i))
    ELit l -> msg 9 (literalEnc l)
    ELam binders body -> msg 10 (absEnc binders body)
    EApp fn args -> msg 11 (appEnc fn args)
    ELet binds body -> msg 12 (bindsEnc binds body)
    ELetRec binds body -> msg 13 (bindsEnc binds body)
    ECase scrut alts fallback ->
      msg 14 (msg 1 (exprEnc scrut) <> rep 2 altEnc alts <> optMsg 3 exprEnc fallback)
    ECtor name tag args ->
      msg 15 (qual 1 name <> u32 2 (fromIntegral tag) <> rep 3 exprEnc args)
    ERecord fields -> msg 16 (rep 1 fieldExprEnc fields)
    EUpdate base fields w -> msg 17 (msg 1 (exprEnc base) <> rep 2 fieldExprEnc fields <> bool_ 3 (w == InPlace))
    EAccess base field -> msg 18 (msg 1 (exprEnc base) <> text 2 field)
    EArray items -> msg 19 (rep 1 exprEnc items)
    EPrim op args ->
      msg 20 (u32 1 (fromIntegral (Prim.primCode op)) <> rep 2 exprEnc args)
    EJoin binds body -> msg 21 (bindsEnc binds body)
    EJump j args -> msg 22 (text 1 j <> rep 2 exprEnc args)
    ETyLam vars body -> msg 23 (repText 1 vars <> msg 2 (exprEnc body))
    ETyApp fn args -> msg 24 (msg 1 (exprEnc fn) <> repType 2 args)
    EWitLam binders body -> msg 25 (absEnc binders body)
    EWitApp fn args -> msg 26 (appEnc fn args)
    ECrash kind -> msg 27 (crashEnc kind)

absEnc :: [Binder] -> Expr -> Enc
absEnc binders body = rep 1 binderEnc binders <> msg 2 (exprEnc body)

appEnc :: Expr -> [Expr] -> Enc
appEnc fn args = msg 1 (exprEnc fn) <> rep 2 exprEnc args

bindsEnc :: [Bind] -> Expr -> Enc
bindsEnc binds body = rep 1 bindEnc binds <> msg 2 (exprEnc body)

fieldExprEnc :: (Field, Expr) -> Enc
fieldExprEnc (field, e) = text 1 field <> msg 2 (exprEnc e)

crashEnc :: CrashKind -> Enc
crashEnc kind =
  case kind of
    Todo place message -> enum_ 1 0 <> optText 2 (Just place) <> msg 3 (exprEnc message)
    IncompleteMatch -> enum_ 1 1
    StackExhausted -> enum_ 1 2
    Unreachable -> enum_ 1 3

binderEnc :: Binder -> Enc
binderEnc (Binder name t s) =
  text 1 name
    <> typ 2 t
    <> spanEnc 3 s

bindEnc :: Bind -> Enc
bindEnc (Bind binder value) =
  msg 1 (binderEnc binder)
    <> msg 2 (exprEnc value)

altEnc :: Alt -> Enc
altEnc (Alt pattern body) =
  msg 1 (patternEnc pattern)
    <> msg 2 (exprEnc body)

-- PATTERNS

patternEnc :: Pattern -> Enc
patternEnc pattern =
  case pattern of
    PVar binder -> msg 1 (binderEnc binder)
    PWild -> unit 2
    PLit l -> msg 3 (literalEnc l)
    PCtor name tag args ->
      msg 4 (qual 1 name <> u32 2 (fromIntegral tag) <> rep 3 patternEnc args)
    PRecord fields -> msg 5 (rep 1 fieldPatternEnc fields)
    PArray items tail_ -> msg 6 (rep 1 patternEnc items <> optMsg 2 binderEnc tail_)
    PAs binder inner -> msg 7 (msg 1 (binderEnc binder) <> msg 2 (patternEnc inner))

fieldPatternEnc :: (Field, Pattern) -> Enc
fieldPatternEnc (field, p) = text 1 field <> msg 2 (patternEnc p)

-- LITERALS

literalEnc :: Literal -> Enc
literalEnc l =
  case l of
    LInt n -> sint32Oneof 1 n
    LInt64 n -> sint64Oneof 2 n
    LUInt32 n -> key 3 WVarint <> varint (fromIntegral n)
    LUInt64 n -> key 4 WVarint <> varint n
    LFloat d -> key 5 WFixed64 <> bytes 8 (B.doubleLE d)
    LFloat32 f -> key 6 WFixed32 <> bytes 4 (B.floatLE f)
    LChar c -> sint32Oneof 7 c
    LString s -> oneofText 8 s
    -- A `BigInt`'s decimal digits, a minus sign first when it is negative,
    -- in the string table as a string literal's text is (Dgmk30).
    LBigInt n -> oneofText 10 (Utf8.fromChars (show n))

sint32Oneof :: Word32 -> Int32 -> Enc
sint32Oneof tag n = key tag WVarint <> varint (zigzag32 n)

sint64Oneof :: Word32 -> Int64 -> Enc
sint64Oneof tag n = key tag WVarint <> varint (zigzag64 n)
