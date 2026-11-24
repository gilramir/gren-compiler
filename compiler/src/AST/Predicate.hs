-- | A refinement's predicate grammar, the parts of it that are tables, written
-- once (geng-lang review-2026-11-21 §8.8, @m4-refine-wrap.md@ §WR85): the
-- operators a predicate may use, and the functions it may call with their
-- operand counts. "Parse.Type" reads a predicate by them, and
-- "Canonicalize.Type" says which module each function must be of.
--
-- The formatter's own parser, @compiler-common@'s @Compiler.Parse.Type@, is
-- Geng and cannot import this; @harness/predicate_grammar.py@ (the refine
-- gate's @predicate-grammar@ case) holds its lists to these, these to
-- @core@'s signatures, and @BigInt@'s annotations in "Canonicalize.Type" to
-- @core@'s.
module AST.Predicate
  ( operators,
    remainders,
    bitsMethods,
    bigIntFunctions,
    bigIntTests,
    containerMember,
    qualifiedArities,
  )
where

import Data.List qualified as List

-- | The operators of a predicate's chain (D808; @//@ since Dgmk6, @^@ since
-- Dgmk31).
operators :: [String]
operators =
  ["+", "-", "*", "//", "^", "<", "<=", ">", ">=", "==", "/=", "&&", "||"]

-- | The remainders a predicate may call, unqualified, each of two operands,
-- divisor first (§WR5, Dgmk6).
remainders :: [String]
remainders =
  ["modBy", "divFloor", "remainderBy"]

-- | @Bitwise@'s methods a predicate may call, qualified, with their operand
-- counts (§WR12, Dgmk12): @core@'s @class Bits@.
bitsMethods :: [(String, Int)]
bitsMethods =
  [ ("and", 2), ("or", 2), ("xor", 2), ("complement", 1), ("popCount", 1),
    ("shiftLeftBy", 2), ("shiftRightBy", 2), ("shiftRightZfBy", 2)
  ]

-- | The @BigInt@ module's functions a predicate may call, with their operand
-- counts (§WR43): those the checker reads exactly, as @bigIntOperation@ does
-- in code; @abs@, @min@ and @max@ a choice the checker splits the comparison
-- on (§WR52). The divisions answer a @Maybe@, and the counts are not a
-- predicate's arithmetic.
bigIntFunctions :: [(String, Int)]
bigIntFunctions =
  [ ("add", 2), ("mul", 2), ("subBy", 2), ("negate", 1),
    ("abs", 1), ("min", 2), ("max", 2),
    ("fromInt", 1), ("fromInt64", 1),
    ("isZero", 1), ("isNegative", 1), ("isEven", 1), ("isOdd", 1),
    ("fitsSigned", 2), ("fitsUnsigned", 2),
    ("and", 2), ("or", 2), ("xor", 2), ("complement", 1),
    ("shiftLeftBy", 2), ("shiftRightBy", 2), ("maskTo", 2), ("toSigned", 2)
  ]

-- | The 'bigIntFunctions' that answer a condition, which @==@ may compare
-- with another, @Maybe.isJust r == BigInt.fitsSigned 32 value@.
bigIntTests :: [String]
bigIntTests =
  ["isZero", "isNegative", "isEven", "isOdd", "fitsSigned", "fitsUnsigned"]

-- | A container's @member@, of a value and the container (§WR47, Dgmk36).
containerMember :: String
containerMember =
  "member"

-- | Every qualified function a predicate may call, by name, with its operand
-- count: what the parser reads before the canonicalizer knows the module. A
-- name in two tables has one count in both, which the harness check holds.
qualifiedArities :: [(String, Int)]
qualifiedArities =
  List.nub (bitsMethods ++ bigIntFunctions ++ [(containerMember, 2)])
