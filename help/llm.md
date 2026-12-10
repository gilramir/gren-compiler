# Geng, for a language model

Geng is a pure, statically typed functional language descended from Elm and
Gren. It builds to JavaScript, the BEAM, native code and WebAssembly. Read
this before writing Geng: what you know of Elm and Gren is mostly right, and
the differences below are where code written from memory goes wrong.

## The syntax in brief

```geng
module Shapes exposing (Shape(..), area, largest)

{-| A module's documentation comment comes before its imports. -}

import Dict exposing (Dict)
import Json.Decode as Decode exposing (Decoder)


type Shape
    = Circle { radius : Float }
    | Square { side : Float }


area : Shape -> Float
area shape =
    when shape is
        Circle { radius } ->
            3.14159 * radius * radius

        Square { side } ->
            side * side


largest : Ord a => Array a -> Maybe a
largest items =
    Array.foldl
        (\x best ->
            when best is
                Nothing ->
                    Just x

                Just b ->
                    Just (max x b)
        )
        Nothing
        items
```

- `when x is` (not `case x of`); `Array` (not `List`): `[ 1, 2, 3 ]`, no `::`.
- No tuples: use a record `{ first = a, second = b }`.
- A constructor takes at most one argument: use a record for more.
- No shadowing: every name in scope is distinct.
- Classes: `Eq`, `Ord`, `Inspect`, `Num`, `Integral`, `Fractional`, `Bits`,
  `Appendable`. A constraint is `Ord a => …` or `(Eq a, Inspect a) => …`. A
  transparent type gets `Eq`, `Ord` and `Inspect` from its structure; an
  abstract one writes `@derive(Eq, Ord, Inspect)` above `type`. You cannot
  declare classes or instances.
- `inspect : Inspect a => a -> String` replaces `Debug.toString`.
- `Int` is 32 bits and wraps. `Int64`, `UInt64`, `UInt32`, `Int8`, `UInt8`,
  `Int16`, `UInt16`, `Float32` and `BigInt` exist. `x // 0` is `0`. Types
  never convert on their own: `toFloat n`, `Math.round f`, `(42 : Int64)`.
- `remainderBy` and `modBy` are methods of `Integral`; there is no `%`.
- A `String` is code points: `String.graphemeLength`, no `String.length`.
- Every effect is a `Task`. `main : Task Never {}`; no `Cmd`, `Sub`,
  `Program` or ports. `Console.write : String -> Task x {}` prints.
- Name what an `exposing` list brings in; do not write `exposing (..)`.
- `Debug.log` and `Debug.todo` are refused in packages and optimized builds.
- Refinements: `(x : Int where 0 <= x)` in a signature; the compiler proves
  each call keeps to it. See `geng help refinements`.
- An `Array.Builder` is used once: keep only the newest one.
  See `geng help ownership`.
- The manifest is `geng.toml`, sources are `src/**/*.geng`, and
  `geng make Main` builds the module `Main`.

## The packages

{{index}}

## Finding more

- `geng doc Module` shows a module; `geng doc Module.name` one name, with its
  signature, comment, refinements and targets; `geng doc name`, with no
  module, finds it in whichever module has it. Look a function up before
  using it rather than guessing its name or argument order.
- `geng doc --search word` finds a name in every package listed above.
- `geng help language` is the full guide to what Geng changes; `geng help`
  lists every topic.
- `--json` on `geng doc` answers in JSON.
