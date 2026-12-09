# Imports

How `import` works in Geng: qualified names, `as`, and an `exposing` list
that names what it brings in.

## `import`

A Geng file is a module. To use another module's values and types, import it
and refer to them by the module's name:

```geng
import Dict

counts : Dict.Dict String Int
counts =
    Dict.singleton "apples" 3
```

A module does not contain other modules. `Json.Decode` is not inside `Json`:
`import Json` gives you nothing of `Json.Decode`, which you import on its
own.

## `as`

A long module name can be shortened:

```geng
import Json.Decode as Decode

name : Decode.Decoder String
name =
    Decode.field "name" Decode.string
```

## `exposing`

An `exposing` list brings names in unqualified. It must name each one:

```geng
import Json.Decode as Decode exposing (Decoder, field)

name : Decoder String
name =
    field "name" Decode.string
```

Do not write `exposing (..)` on an import. With it, the names in your module
depend on the version of a dependency: a package adding a function in a minor
release can make a name of yours ambiguous and break your build without you
or its author doing anything wrong. Geng's rule is that an import names what
it brings in, and the compiler refuses `exposing (..)` with the list of names
the module uses from it. `exposing (Type(..))` stays allowed, since a type's
constructors change only in a major release:

```geng
import Maybe exposing (Maybe(..))
```

A module's own header lists what it exposes too, by the same rule:
`module Main exposing (main)`, not `module Main exposing (..)`, which is
refused with everything the module declares.

## Names that are not found

When a name is not found, check that its module is imported, that it is
spelled as the module spells it, and that the module exposes it.
`geng doc Module` shows what a module exposes, and `geng doc --search word`
finds a name in every package the project can reach.

## Default imports

Every module starts with these, written or not:

```
import Basics exposing (..)
import Debug
import Inspect exposing (Inspect)
import Array exposing (Array)
import Maybe exposing (Maybe(..))
import Result exposing (Result(..))
import String exposing (String)
import Char exposing (Char)
```

`Basics` holds the operators and the number classes. `Inspect` brings the
`inspect` method with its class. `Debug` is for development only
(`geng help hint optimize`).

## Ambiguous names

Two imports that expose the same name make it ambiguous wherever it is used
unqualified. Use the qualified name, `Dict.get` or `Array.get`, or expose it
from one import only.

## Two modules of one name

An `import` names a module, never a package, so the compiler must find just
one module of that name:

- A module of your own, or of a package in `[dependencies]`, takes the name
  from the standard library's module of that name, `core`'s included: with
  a `src/Time.geng` of your own, `import Time` is yours. `core` and the
  packages that use its `Time` still get theirs, but your modules cannot
  reach it.
- The eight default imports keep their names, since every module imports
  them without writing it: `Basics`, `Array`, `Maybe`, `Result`, `String`,
  `Char`, `Debug` and `Inspect`. A module of your own by one of those names
  is an error.
- Two packages in `[dependencies]` that expose a module of one name are an
  error naming both, where the module is imported. Keep one of them.
- A module of your own and a module of a package in `[dependencies]` with
  one name are an error. Rename yours.

So a module added to the standard library later never changes what your
program already imports.
