# Implicit casts

Geng never converts between number types on its own: an `Int` and a `Float`
do not mix until you convert one.

Arithmetic takes two values of one type in the `Num` class and answers that
type: `Int`, `Float`, the sized integers such as `UInt64`, or `BigInt`. So
`n + 1.5` with `n : Int` is refused, as is adding an `Int8` to an `Int`.

Convert explicitly:

```geng
half : Int -> Float
half n =
    toFloat n / 2
```

and back with `Math.round`, `Math.floor`, `Math.ceiling` or
`Math.truncate`, each of which says what it does with the fraction. The sized
integers have their own, such as `Int64.round`, and conversions that say what
happens to a value that does not fit: `geng doc --search toInt` lists them.

## Why

A conversion the compiler inserts is one you cannot see: a value changes type
far from where you wrote it, and an error shows up somewhere else. An
explicit one also forces the question the implicit one hides, such as which
way a `Float` rounds, or what a value too large for an `Int8` becomes.

A number literal takes the type its place needs: `1` is an `Int` or a
`Float`, and `1.5` only a `Float`.
