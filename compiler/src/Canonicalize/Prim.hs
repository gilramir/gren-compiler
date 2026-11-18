{-# LANGUAGE OverloadedStrings #-}
{-# OPTIONS_GHC -Wall #-}

-- | The type a primitive has, which is what makes @\@prim@ unlike @\@extern@.
--
-- @docs/core.md@ C13:
--
-- > unlike @\@extern@ both sides are compiler-known: the compiler checks the
-- > declared type against its own table and rejects a mismatch.
--
-- This is that table. It is /partial/, and deliberately so — see 'primType'.
module Canonicalize.Prim
  ( Lookup (..),
    lookup,
    primType,
  )
where

import AST.Canonical qualified as Can
import Core.Prim (ArrPrim (..), BigPrim (..), BytesPrim (..), ConvPrim (..), DictPrim (..), FloatPrim (..), FloatType (..), IntPrim (..), IntType (..), PrimOp (..), StrPrim (..), TaskPrim (..), TransientPrim (..))
import Core.Prim qualified as Prim
import Data.Map qualified as Map
import Data.Name qualified as Name
import Data.Text qualified as Text
import Gren.ModuleName qualified as ModuleName
import Prelude hiding (lookup)

-- | What the name in a @\@prim("...")@ turned out to be.
data Lookup
  = -- | `Core.Prim` has no primitive of this name.
    Unknown
  | -- | A real primitive, whose Gren type this table does not carry yet.
    NoTypeYet
  | Found PrimOp Can.Annotation

-- | The name @core@ wrote, answered against both tables at once.
--
-- The annotation's free variables are the type's own: the folds are the first
-- polymorphic entries (@str_foldl@'s accumulator), and none of them is
-- constrained, since a primitive never is (C13).
lookup :: Name.Name -> Lookup
lookup name =
  case Prim.primFromName (Text.pack (Name.toChars name)) of
    Nothing -> Unknown
    Just op ->
      case primType op of
        Nothing -> NoTypeYet
        Just tipe -> Found op (Can.Forall (Map.fromList [(v, []) | v <- freeVars tipe]) tipe)

freeVars :: Can.Type -> [Name.Name]
freeVars tipe =
  case tipe of
    Can.TVar v -> [v]
    Can.TLambda a b -> freeVars a ++ freeVars b
    Can.TType _ _ args -> concatMap freeVars args
    _ -> []

-- | The type @core@ must declare a primitive with, or 'Nothing' when the table
-- has no entry for it yet.
--
-- __Why the table has holes.__ Every entry here is mechanical: an integer
-- primitive's type is read off its width and its shape, a conversion's off the
-- two widths in its name. Nothing is a judgement call, so nothing here is a
-- guess. The @arr_@, @tr_@ and @task_@ groups are not
-- like that — C13's table said what @str_cmp@ /does/ and not what it returns,
-- and @Transient@ and @Source@ are types @core@ does not have yet. An entry
-- invented for one of those would be speculation compiled into the compiler
-- and checked by nothing, so those primitives have no entry and a @\@prim@
-- naming one is rejected as not available yet. Each entry lands with the Geng
-- type it names: @str_@'s landed with D206–D211 (@m1b-str-prim.md@ §Z3), and
-- @bytes_@'s and @bt_@'s with D233 (@m1b-bytes-prim.md@ §BY4).
--
-- The four widths\' /types/ were named here before they existed, which cost
-- nothing while a declaration could not mention them. They exist as of
-- @docs/m1b-int.md@ §I13, so every entry below is now reachable and @core@
-- declares a binding at nearly all of them — the exception is the four
-- @*_bits@ conversions, which are A9\'s and wait for @m1b-ryu.md@ §Y7.
primType :: PrimOp -> Maybe Can.Type
primType op =
  case op of
    IntOp t p -> Just (intType (intWidth t) p)
    FloatOp t p -> Just (floatType (floatWidth t) p)
    ConvOp p -> Just (convType p)
    StrOp p -> strType p
    BytesOp p -> bytesType p
    ArrOp p -> Just (arrType p)
    TransientOp p -> Just (transientType p)
    TaskOp p -> taskType p
    DictOp p -> Just (dictType p)
    BigOp p -> Just (bigType p)
    -- S8's barrier, handed the finished line (D158): @Debug.log@ renders with
    -- @inspect@ in Geng and is the one binding at it.
    DebugLog -> Just (fn [tString, Can.TVar "a"] (Can.TVar "a"))

-- INTEGERS

-- | The shift primitives take an @Int@ count at every width, which is the type
-- a count has in @Bitwise@ and the type every backend wants: a shift by more
-- than 63 is a precondition violation, not a number a wider type would help
-- express.
intType :: Can.Type -> IntPrim -> Can.Type
intType w p =
  case p of
    IAdd -> binary w
    ISub -> binary w
    IMul -> binary w
    IDiv -> binary w
    IRem -> binary w
    IAnd -> binary w
    IOr -> binary w
    IXor -> binary w
    INeg -> unary w
    INot -> unary w
    IEq -> comparison w
    ILt -> comparison w
    IShl -> shift w
    IShr -> shift w
    IUshr -> shift w
    IClz -> unary w
    IPopcnt -> unary w

-- BIGINT

-- | Dgmk30's @BigInt@ (geng-lang @m4-refine-wrap.md@): its arithmetic,
-- comparisons and bit operations as an integer type's are, and its
-- conversions to and from @Int@ and @Int64@.
bigType :: BigPrim -> Can.Type
bigType p =
  case p of
    BigAdd -> binary tBigInt
    BigSub -> binary tBigInt
    BigMul -> binary tBigInt
    BigNeg -> unary tBigInt
    BigQuot -> binary tBigInt
    BigRem -> binary tBigInt
    BigEq -> comparison tBigInt
    BigLt -> comparison tBigInt
    BigAnd -> binary tBigInt
    BigOr -> binary tBigInt
    BigXor -> binary tBigInt
    BigShl -> shift tBigInt
    BigShr -> shift tBigInt
    BigFromI32 -> Can.TLambda tInt tBigInt
    BigFromI64 -> Can.TLambda tInt64 tBigInt
    BigToI64 -> Can.TLambda tBigInt tInt64

-- FLOATS

floatType :: Can.Type -> FloatPrim -> Can.Type
floatType w p =
  case p of
    FAdd -> binary w
    FSub -> binary w
    FMul -> binary w
    FDiv -> binary w
    FNeg -> unary w
    FAbs -> unary w
    FSqrt -> unary w
    FFloor -> unary w
    FCeil -> unary w
    FTrunc -> unary w
    FEq -> comparison w
    FLt -> comparison w
    FIsNan -> Can.TLambda w tBool
    FIsInf -> Can.TLambda w tBool

-- CONVERSIONS

-- | Every conversion but @f64_from_words@ is one argument and one result, and
-- the two are read off the name. @f64_bits@ and @f32_bits@ are unsigned, which is the width Ryu's
-- reference implementation uses and what @docs/m1b-ryu.md@ §Y7 ports.
convType :: ConvPrim -> Can.Type
convType p =
  case p of
    I32ToI64 -> Can.TLambda tInt tInt64
    U32ToI64 -> Can.TLambda tUInt32 tInt64
    U32ToU64 -> Can.TLambda tUInt32 tUInt64
    I64ToI32 -> Can.TLambda tInt64 tInt
    U64ToU32 -> Can.TLambda tUInt64 tUInt32
    I32AsU32 -> Can.TLambda tInt tUInt32
    U32AsI32 -> Can.TLambda tUInt32 tInt
    I64AsU64 -> Can.TLambda tInt64 tUInt64
    U64AsI64 -> Can.TLambda tUInt64 tInt64
    I32ToF64 -> Can.TLambda tInt tFloat
    I64ToF64 -> Can.TLambda tInt64 tFloat
    U64ToF64 -> Can.TLambda tUInt64 tFloat
    F64ToI32Trunc -> Can.TLambda tFloat tInt
    F64ToI64Trunc -> Can.TLambda tFloat tInt64
    F32ToF64 -> Can.TLambda tFloat32 tFloat
    F64ToF32 -> Can.TLambda tFloat tFloat32
    F64Bits -> Can.TLambda tFloat tUInt64
    F64FromBits -> Can.TLambda tUInt64 tFloat
    F32Bits -> Can.TLambda tFloat32 tUInt32
    F32FromBits -> Can.TLambda tUInt32 tFloat32
    CharToI32 -> Can.TLambda tChar tInt
    I32ToChar -> Can.TLambda tInt tChar
    F64FromDecimal -> Can.TLambda tString tFloat
    I8ToI32 -> Can.TLambda tInt8 tInt
    U8ToI32 -> Can.TLambda tUInt8 tInt
    I16ToI32 -> Can.TLambda tInt16 tInt
    U16ToI32 -> Can.TLambda tUInt16 tInt
    I32ToI8 -> Can.TLambda tInt tInt8
    I32ToU8 -> Can.TLambda tInt tUInt8
    I32ToI16 -> Can.TLambda tInt tInt16
    I32ToU16 -> Can.TLambda tInt tUInt16
    F64HighWord -> Can.TLambda tFloat tInt
    F64LowWord -> Can.TLambda tFloat tInt
    F64FromWords -> Can.TLambda tInt (Can.TLambda tInt tFloat)

-- STRINGS

-- | D206's table. An offset is an @Int@ here: a primitive's JavaScript is an
-- expression and cannot build @core@'s @String.Offset@, which is a box in a
-- development build (@m1b-extern.md@ §H16.1), so @String.gren@ wraps what these
-- answer. The two retired primitives have no type, so no @core@ can name them.
strType :: StrPrim -> Maybe Can.Type
strType p =
  case p of
    SLength -> Just (fn [tString] tInt)
    SAppend -> Just (fn [tString, tString] tString)
    -- D1056: made only by the appends pass; no @\@prim@ declares it.
    SAppendU -> Just (fn [tString, tString] tString)
    SAppendUU -> Just (fn [tString, tString] tString)
    -- D1059: made only by the appends pass; no @\@prim@ declares it.
    SFresh -> Just (fn [tString] tString)
    SSlice -> Just (fn [tString, tInt, tInt] tString)
    SEq -> Just (fn [tString, tString] tBool)
    SCmp -> Just (fn [tString, tString] tInt)
    SFoldl -> Just fold
    SFoldr -> Just fold
    SToCodepoints -> Nothing
    SFromCodepoints -> Just (fn [Can.TType ModuleName.array "Array" [tChar]] tString)
    SIndexOf -> Nothing
    SToUtf8 -> Just (fn [tString] tBytes)
    SFromUtf8 -> Just (fn [tBytes] tString)
    SUtf8Valid -> Just (fn [tBytes] tBool)
    SEnd -> Just (fn [tString] tInt)
    SFind -> Just (fn [tString, tString, tInt] tInt)
    SFindLast -> Just (fn [tString, tString, tInt] tInt)
    SOffsetToIndex -> Just (fn [tString, tInt] tInt)
    SNext -> Just (fn [tString, tInt] tInt)
    SPrev -> Just (fn [tString, tInt] tInt)
    SCharAt -> Just (fn [tString, tInt] tChar)
    SJoin -> Just (fn [tString, Can.TType ModuleName.array "Array" [tString]] tString)
  where
    b = Can.TVar "b"
    fold = fn [tString, b, fn [tChar, b] b] b

-- BYTES

-- | D233's eight, @bytes_from_array@, which D1018 gave a type again, and
-- D1031's seven over @Bytes.Owned.Owned@. The transient is
-- @Bytes.Transient.Transient@, declared in a module @core@ does not expose;
-- the three retired primitives have no type.
bytesType :: BytesPrim -> Maybe Can.Type
bytesType p =
  case p of
    BLength -> Just (fn [tBytes] tInt)
    BGetU8 -> Just (fn [tBytes, tInt] tUInt8)
    BSlice -> Just (fn [tBytes, tInt, tInt] tBytes)
    BAppend -> Nothing
    BEq -> Just (fn [tBytes, tBytes] tBool)
    BCmp -> Nothing
    BToArray -> Nothing
    BFromArray -> Just (fn [Can.TType ModuleName.array "Array" [tUInt8]] tBytes)
    BtNew -> Just (fn [tInt] tTransient)
    BtSetU8 -> Just (fn [tTransient, tInt, tInt] tTransient)
    BtToBytes -> Just (fn [tTransient] tBytes)
    BtSetBytes -> Just (fn [tTransient, tInt, tBytes] tTransient)
    BtLength -> Just (fn [tTransient] tInt)
    BoFromBuilder -> Just (fn [tBuilder] tOwned)
    BoLength -> Just (fn [tOwned] tInt)
    BoGetU8 -> Just (fn [tOwned, tInt] tUInt8)
    BoAppendTo -> Just (fn [tBuilder, tOwned, tInt, tInt] tBuilder)
    BoTakeFirst -> Just (fn [tOwned, tInt] tOwned)
    BoToBytes -> Just (fn [tOwned] tBytes)
    -- D1032: made only by the drop pass; no @\@prim@ declares it.
    BoDrop -> Just (fn [tOwned, Can.TVar "b"] (Can.TVar "b"))
    -- Dnene27: bytes, lo, hi, from, stop; an index.
    BSpanWithin -> Just (fn [tBytes, tInt, tInt, tInt, tInt] tInt)
  where
    tTransient = Can.TType ModuleName.bytesTransient "Transient" []
    tOwned = Can.TType ModuleName.bytesOwned "Owned" []
    tBuilder = Can.TType ModuleName.arrayTransient "Transient" [tUInt8]

-- ARRAYS

-- | D236's fourteen (@docs/m1b-arr-prim.md@ §AR2), which is C13's list with
-- nothing added and nothing retired.
--
-- Every one is polymorphic in the element, and none of them is constrained: an
-- @Array@ is flat and dense whatever it holds (C7), and a primitive never
-- carries a class (C13). The index rules are @core@\'s, not these: each of
-- these has C13\'s in-range precondition and D239 puts the negative index, the
-- clamping and the crossed bounds in Geng around them.
arrType :: ArrPrim -> Can.Type
arrType p =
  case p of
    ALength -> fn [tArray] tInt
    AGet -> fn [tArray, tInt] a
    ASet -> fn [tArray, tInt, a] tArray
    ASlice -> fn [tArray, tInt, tInt] tArray
    AAppend -> fn [tArray, tArray] tArray
    AInsert -> fn [tArray, tInt, a] tArray
    ARemove -> fn [tArray, tInt] tArray
    -- D1056: made only by the appends pass; no @\@prim@ declares it.
    AAppendU -> fn [tArray, tArray] tArray
    AAppendUU -> fn [tArray, tArray] tArray
    -- D1059: made only by the appends pass; no @\@prim@ declares it.
    AFresh -> fn [tArray] tArray
  where
    a = Can.TVar "a"
    tArray = Can.TType ModuleName.array "Array" [a]

-- | C7\'s transient, whose type is @Array.Transient.Transient@ — a module
-- @core@ does not expose (D240), as the bytes transient\'s is. Each operation
-- answers the transient it was given, and a non-linear use copies rather than
-- corrupting what it was taken from; nothing here checks linear use.
transientType :: TransientPrim -> Can.Type
transientType p =
  case p of
    TrNew -> fn [tInt] tTransient
    TrFromArray -> fn [tArray] tTransient
    TrPush -> fn [tTransient, a] tTransient
    TrSet -> fn [tTransient, tInt, a] tTransient
    TrGet -> fn [tTransient, tInt] a
    TrLength -> fn [tTransient] tInt
    TrToArray -> fn [tTransient] tArray
    TrFill -> fn [tTransient, tInt, tInt, a] tTransient
    TrSetArray -> fn [tTransient, tInt, tArray] tTransient
    TrCopyWithin -> fn [tTransient, tInt, tInt, tInt] tTransient
    TrGenerate -> fn [tTransient, tInt, tInt, fn [tInt] a] tTransient
    TrSlice -> fn [tTransient, tInt, tInt] tArray
    TrRotate -> fn [tTransient, tInt, tInt, tInt] tTransient
    TrAppendSlice -> fn [tTransient, tTransient, tInt, tInt] tTransient
    -- D1026: made only by the drop pass; no @\@prim@ declares it.
    TrDrop -> fn [tTransient, b] b
    -- Dnene5: TrNew, crashing on a count below 0.
    TrNewOrCrash -> fn [tInt] tTransient
    -- Dnene32: a code point's UTF-8 onto bytes; a run of words alike under
    -- a mask; words' low bytes onto bytes.
    TrPushUtf8 -> fn [tBytesT, tInt] tBytesT
    TrSpanMasked -> fn [tWordsT, tInt64, tInt64, tInt, tInt] tInt
    TrAppendNarrowed -> fn [tBytesT, tWordsT, tInt, tInt] tBytesT
  where
    a = Can.TVar "a"
    b = Can.TVar "b"
    tArray = Can.TType ModuleName.array "Array" [a]
    tTransient = Can.TType ModuleName.arrayTransient "Transient" [a]
    tBytesT = Can.TType ModuleName.arrayTransient "Transient" [tUInt8]
    tWordsT = Can.TType ModuleName.arrayTransient "Transient" [tInt64]

-- | D579's @Dict@ transient (D582, geng-lang @m3-fold.md@ §FL10), over the
-- node @core@'s @Dict@ declares: an owner is an @Int@, the node's colour is
-- @Dict@'s own @NColor@, and every one but the owner answers a node.
dictType :: DictPrim -> Can.Type
dictType p =
  case p of
    DictOwner -> fn [tUnit] tInt
    DictNode -> fn [tInt, tColor, k, v, tDict, tDict] tDict
    DictEdit -> fn [tInt, tDict, tColor, tDict, tDict] tDict
    DictEditValue -> fn [tInt, tDict, v] tDict
  where
    k = Can.TVar "k"
    v = Can.TVar "v"
    tDict = Can.TType ModuleName.dict "Dict" [k, v]
    tColor = Can.TType ModuleName.dict "NColor" []

-- | The @Task@ tree (D246, D282, D283; @m1b-source.md@ §SO22). Each type is the
-- signature @Task@ or @Process@ exposes the function under, so @core@ declares
-- the exposed function as the primitive rather than wrapping it.
--
-- @task_race@ takes the first task apart from the rest, as @Task.race@ does
-- (D110), so a race between no tasks cannot be written rather than being a
-- precondition. @task_finally@ has no type: @finally@ is Geng over @bracket@
-- (D103), and D282 retired the code, as D232 retired four of @bytes_@'s.
taskType :: TaskPrim -> Maybe Can.Type
taskType p =
  case p of
    TaskSucceed -> Just (fn [a] (tTask x a))
    TaskFail -> Just (fn [x] (tTask x a))
    TaskAndThen -> Just (fn [fn [a] (tTask x b), tTask x a] (tTask x b))
    TaskOnError -> Just (fn [fn [x] (tTask y a), tTask x a] (tTask y a))
    TaskConcurrent -> Just (fn [tArray (tTask x a)] (tTask x (tArray a)))
    TaskRace -> Just (fn [tTask x a, tArray (tTask x a)] (tTask x a))
    TaskBracket -> Just (fn [tTask x r, fn [r] (tTask tNever tUnit), fn [r] (tTask x a)] (tTask x a))
    TaskFinally -> Nothing
    TaskMap2 -> Just (fn [fn [a, b] c, tTask x a, tTask x b] (tTask x c))
    TaskSpawn -> Just (fn [tTask x a] (tTask y tProcessId))
    TaskKill -> Just (fn [tProcessId] (tTask x tUnit))
    TaskParallel -> Just (fn [tArray (tTask x a)] (tTask x (tArray a)))
    TaskContext -> Just (fn [] (tTask x (tArray tContextEntry)))
    TaskWithContext -> Just (fn [tArray tContextEntry, tTask x a] (tTask x a))
    TaskMap -> Just (fn [fn [a] b, tTask x a] (tTask x b))
    _ -> sourceType p
  where
    a = Can.TVar "a"
    b = Can.TVar "b"
    c = Can.TVar "c"
    r = Can.TVar "r"
    x = Can.TVar "x"
    y = Can.TVar "y"
    tArray t = Can.TType ModuleName.array "Array" [t]
    tNever = Can.TType ModuleName.basics "Never" []
    tProcessId = Can.TType ModuleName.process "Id" []

-- | D71's mailbox (@ffi.md@ F4).
--
-- @source_new@ takes no argument at all (D252), which makes it the table's only
-- zero-arity entry: @Source.new@ is a @Task@, and a @Task@ is a description
-- that allocates nothing until it is run, so a unit argument would buy no delay
-- the type does not already give. 'fn' over an empty list is the result type,
-- so nothing here is special-cased.
--
-- __@source_next@ answers an @Array@, not a @Maybe@__ (D254), empty meaning the
-- source is closed and drained. The reason is the one D239 gave for @arr_get@
-- and D206 for @str_find@: a primitive answers a sentinel and Geng builds the
-- @Maybe@ around it. Here it is forced rather than chosen — the helper that
-- would build a @Just@ is emitted JavaScript, and the constructor it named
-- would be a name the linker had no reason to keep, since a type mentioning
-- @Maybe@ creates no dependency on its constructors and a @when@ tests a tag
-- rather than calling one.
sourceType :: TaskPrim -> Maybe Can.Type
sourceType p =
  case p of
    SourceNew -> Just (fn [] (tTask (Can.TVar "x") tSource))
    SourceNext -> Just (fn [tSource] (tTask (Can.TVar "x") tArray))
    SourceClose -> Just (fn [tSource] (tTask (Can.TVar "x") tUnit))
    -- D1100: @deliver@'s @Bool@ is whether the source took the event, and
    -- @Source.deliver@ makes @False@ its @Closed@ failure in Geng, so the
    -- table names no type of @core@'s beyond @Source@.
    SourceEmit -> Just (fn [tSource, a] (tTask (Can.TVar "x") tUnit))
    SourceDeliver -> Just (fn [tSource, a] (tTask (Can.TVar "x") tBool))
    _ -> Nothing
  where
    a = Can.TVar "a"
    tSource = Can.TType ModuleName.source "Source" [a]
    tArray = Can.TType ModuleName.array "Array" [a]

tTask :: Can.Type -> Can.Type -> Can.Type
tTask x ok = Can.TType ModuleName.taskInternal "Task" [x, ok]

tUnit :: Can.Type
tUnit = Can.TRecord Map.empty Nothing

-- | One entry of a Geng process's context (D449): @{ key : String, value :
-- String }@.
tContextEntry :: Can.Type
tContextEntry =
  Can.TRecord
    (Map.fromList [("key", Can.FieldType 0 tString), ("value", Can.FieldType 1 tString)])
    Nothing

fn :: [Can.Type] -> Can.Type -> Can.Type
fn args result = foldr Can.TLambda result args

tString :: Can.Type
tString = Can.TType ModuleName.string "String" []

tBytes :: Can.Type
tBytes = Can.TType ModuleName.bytes "Bytes" []

-- SHAPES

binary :: Can.Type -> Can.Type
binary w = Can.TLambda w (Can.TLambda w w)

unary :: Can.Type -> Can.Type
unary w = Can.TLambda w w

comparison :: Can.Type -> Can.Type
comparison w = Can.TLambda w (Can.TLambda w tBool)

shift :: Can.Type -> Can.Type
shift w = Can.TLambda w (Can.TLambda tInt w)

-- THE WIDTHS

intWidth :: IntType -> Can.Type
intWidth t =
  case t of
    I32 -> tInt
    I64 -> tInt64
    U32 -> tUInt32
    U64 -> tUInt64

floatWidth :: FloatType -> Can.Type
floatWidth t =
  case t of
    F64 -> tFloat
    F32 -> tFloat32

tInt :: Can.Type
tInt = Can.TType ModuleName.basics "Int" []

tInt64 :: Can.Type
tInt64 = Can.TType ModuleName.basics "Int64" []

tUInt32 :: Can.Type
tUInt32 = Can.TType ModuleName.basics "UInt32" []

tUInt64 :: Can.Type
tUInt64 = Can.TType ModuleName.basics "UInt64" []

tBigInt :: Can.Type
tBigInt = Can.TType ModuleName.basics "BigInt" []

-- | D342's four (@arithmetic.md@ A12), which no 'IntType' names: they have
-- no operations of their own, only the conversions to and from @Int@.
tInt8 :: Can.Type
tInt8 = Can.TType ModuleName.basics "Int8" []

tUInt8 :: Can.Type
tUInt8 = Can.TType ModuleName.basics "UInt8" []

tInt16 :: Can.Type
tInt16 = Can.TType ModuleName.basics "Int16" []

tUInt16 :: Can.Type
tUInt16 = Can.TType ModuleName.basics "UInt16" []

tFloat :: Can.Type
tFloat = Can.TType ModuleName.basics "Float" []

tFloat32 :: Can.Type
tFloat32 = Can.TType ModuleName.basics "Float32" []

tBool :: Can.Type
tBool = Can.TType ModuleName.basics "Bool" []

tChar :: Can.Type
tChar = Can.TType ModuleName.char "Char" []
