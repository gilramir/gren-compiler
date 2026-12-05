# Type annotations

A type annotation that does not match its definition: either the annotation
or the code is not what you meant, and the compiler cannot tell which.

## Too general

```
addPair : a -> a -> a
addPair x y =
    x + y
```

The annotation says `addPair` takes two values of any type, but `+` only
works on types in the `Num` class. Say so with a constraint:

```geng
addPair : Num a => a -> a -> a
addPair x y =
    x + y
```

The same goes for `==` (`Eq a =>`), `<` and `compare` (`Ord a =>`),
`inspect` (`Inspect a =>`) and the other classes. Several are written
`(Eq a, Inspect a) =>`.

## In conflict with itself

```
addInts : Int -> Int -> Float
addInts x y =
    x + y
```

Both sides of `+` are the same type, and so is its answer, so two `Int`s add
up to an `Int`. Change the annotation, or convert with `toFloat`
(`geng help hint implicit-casts`).

## Finding the mismatch

When an error is hard to place, annotate the helpers in a `let` too. Each
annotation is a statement the compiler checks, so the error moves to the
first place where the code and what you meant part ways. `geng doc` shows the
type of anything in a package, which helps when a call is the problem.
