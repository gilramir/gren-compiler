# Missing patterns

A `when` must have a branch for every value it can be given; the compiler
lists the ones it found missing.

```
type Color
    = Red
    | Green
    | Blue


toName : Color -> String
toName color =
    when color is
        Red ->
            "red"

        Green ->
            "green"
```

`Blue` has no branch, so the program would have nothing to do with it. Add
the branch:

```geng
type Color
    = Red
    | Green
    | Blue


toName : Color -> String
toName color =
    when color is
        Red ->
            "red"

        Green ->
            "green"

        Blue ->
            "blue"
```

## Writing branches later

While you work, `Debug.todo` stands in for a branch you have not written:

```
        Blue ->
            Debug.todo "blue"
```

It crashes if reached, and `Debug` is refused in an optimized build and in a
package (`geng help hint optimize`), so it cannot ship.

## A catch-all

`_ ->` matches everything not matched above it. Use it when the remaining
values really are handled alike. It also means that a constructor added later
falls into it silently; listing the constructors makes the compiler tell you
about each new one.

## Numbers and strings

A `when` on an `Int` or a `String` cannot list every value, so it needs a
`_` branch.

## Arrays

An array pattern matches arrays of one length. `[]`, `[ x ]` and
`[ x, y ]` together still leave longer arrays, so add a `_` branch, or use
`Array.first`, `Array.popFirst` and the like.
