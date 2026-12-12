# Documentation

What `geng generate docs` asks of a package's documentation, and how to
write it so `geng doc` shows something useful.

A package's exposed modules are documented in their source. `geng package
docs` writes it out as `docs.json`, and refuses a package with a gap:

- **A module comment.** Each exposed module has a `{-| -}` comment between
  its `module` line and its imports.
- **`@docs` lines.** The module comment lists every exposed name on
  `@docs` lines, in the order a reader should meet them, with text between
  that introduces each group. A name the module exposes and no `@docs`
  line lists is refused, and so is a `@docs` name the module does not expose.
- **A comment on each exposed value, type, alias and class**, directly above
  it. Start with what it is for, and show a call with its answer.
- **A comment on a class's method, if it needs its own.** The class's
  comment is required, and a method may have one too, on the rows above
  its name and starting at its column. `geng doc` shows it with the
  class:

  ```geng
  class Area a where
      {-| How much room it covers, in square units. -}
      area : a -> Float
  ```

- **A type annotation on each exposed value.** `geng doc` shows the type as
  you wrote it, so use type variable names that say something.
- **A comment on each written instance.** An instance can mean anything
  its author chose, so it says what it does: which values it calls equal,
  what order it puts them in. Only the packages the toolchain ships may
  declare instances today; your own types get theirs from `@derive` or,
  when transparent, from their structure.
- **An `Ordering:` line for an abstract type that derives `Ord`.** A reader
  cannot see the structure the derived order follows, so the type's comment
  has a line starting `Ordering:` that says it, such as
  `Ordering: earlier times are less.`

```geng
module Temperature exposing (Celsius, fromDegrees, warmer)

{-| Temperatures in degrees Celsius.

@docs Celsius, fromDegrees, warmer

-}


{-| A temperature.

Ordering: colder temperatures are less.

-}
@derive(Eq, Ord, Inspect)
type Celsius
    = Celsius Float


{-| The temperature of this many degrees. -}
fromDegrees : Float -> Celsius
fromDegrees degrees =
    Celsius degrees


{-| Whether the first is warmer than the second.

    warmer (fromDegrees 20) (fromDegrees 10) == True

-}
warmer : Celsius -> Celsius -> Bool
warmer a b =
    a > b
```

`geng doc` shows the rest from the code: each module's targets, a value's
refinements, a type's instances and where each came from, a class's methods.
