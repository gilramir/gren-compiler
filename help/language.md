# Geng for Elm and Gren programmers

What Geng keeps from Gren and Elm, what it changes, and where to read more:
classes, sized numbers, tasks as the whole of effects, externs, packages
from git, refinement types and ownership.

Geng began as a fork of Gren, which began as a fork of Elm. If you know
either, most of a Geng program will read as you expect. This page lists the
differences, each with a short example and the topic that says more. Every
example marked `geng` here is compiled by the compiler's tests.

## What stays

From Gren, unchanged:

- modules and `import`, with qualified names;
- `when … is`, `let … in`, `if … then … else`, lambdas and `|>`;
- records, including extensible records, and record update;
- `Array` as the sequence type, with literals and patterns;
- `Maybe` and `Result`, and no exceptions, no `null`, no mutation;
- a name may not be shadowed;
- type inference, with annotations optional (and expected at the top level).

From Elm, Gren had already changed what Geng keeps: arrays instead of lists,
`when … is` instead of `case … of`, no tuples (use a record), and a custom
type's constructor takes at most one argument (use a record for more).

```geng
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
```

Source files end in `.geng`, and the manifest is `geng.toml`
(`geng help hint init`).

## A program

`main` is a task, and the program ends when it completes:

```geng
module Main exposing (main)

import Console
import Task exposing (Task)


main : Task Never {}
main =
    Console.write ("2 + 2 = " ++ String.fromInt (2 + 2) ++ "\n")
```

There is no `Cmd`, `Sub`, `Program`, `port` or effect manager. Every effect
is a `Task`, chained with `Task.andThen`, run side by side with
`Task.concurrent`, and cleaned up with `Task.bracket` and `Task.finally`.
`Console.write` and `Console.writeErr` are `core`'s, on every target. What
arrives from outside over time, such as timer ticks or messages, arrives in a
`Source`, which a task loop reads with `Source.next`.

Access to the host, such as the file system, is a permission that only the
application can mint, with an `initialize` task: a package you depend on
cannot reach the file system unless you hand it the permission.

A crash, such as `Debug.todo` reached, exits with status 1.

## Numbers

| | Elm and Gren | Geng |
|---|---|---|
| `Int` | a JavaScript number | exactly 32 bits, wrapping |
| other integers | none | `Int8`, `UInt8`, `Int16`, `UInt16`, `UInt32`, `Int64`, `UInt64`, and `BigInt` |
| `Float32` | none | yes, beside `Float` |
| `x // 0` | `Infinity` or a crash | `0`: arithmetic is total |
| `nan == nan` | `False` | `True`, so a `Float` can key a `Dict` |
| `number` | a built-in supertype | the classes `Num`, `Integral`, `Fractional` (in `Basics`) and `Bits` (in `Bitwise`) |

A literal is an `Int` or a `Float` unless its place asks for another type:

```geng
big : Int64
big =
    (42 : Int64)


half : Int -> Float
half n =
    toFloat n / 2
```

A pattern matches a number of any integer type, a negative one too, with its
minus sign right before the digits:

```geng
sign : Int -> String
sign n =
    when n is
        -1 ->
            "minus one"

        0 ->
            "zero"

        _ ->
            "other"
```

Gren refuses a negative number in a pattern.

Types never convert on their own (`geng help hint implicit-casts`).
`Math` holds `round`, `floor`, `sqrt`, `sin` and the rest; each gives the
same bits on every target. `String.fromFloat 123` is `"123.0"`.

## Classes

Equality, ordering and printing are classes:

```geng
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

- `Eq`, `Ord` and `Inspect` come from a type's structure. A type whose
  constructors are exposed has them without asking. A type exposed without
  its constructors asks with `@derive`:

  ```geng
  @derive(Eq, Ord, Inspect)
  type Id
      = Id Int
  ```

- `==` on a function is a compile error, not a crash.
- A `Dict` or `Set` key is any `Ord` type, your own custom types included.
- `++` is the `Appendable` class's method, for strings and arrays.
- A constraint is written before the type: `Num a => a -> a`, or
  `(Eq a, Inspect a) => …` for several.
- Classes have one parameter, so there is no `Functor` or `Monad`.
- Only the packages the toolchain ships may declare a class or an instance
  for now. Your own types get theirs from their structure or `@derive`.

`geng doc Basics.Ord` shows a class with its methods and instances, and
the words of each method that has a doc comment of its own.

## `inspect` and `Debug`

`Debug.toString` is gone. `inspect` turns any `Inspect` value into a string,
the same on every target, and works everywhere, packages and optimized builds
included:

```geng
describe : Inspect a => a -> String
describe value =
    "the value is " ++ inspect value
```

`Debug.log` and `Debug.todo` are for development: an optimized build and a
package refuse them (`geng help hint optimize`).

## Strings and characters

A `String` is a sequence of Unicode code points, never holding a lone
surrogate. Indexes count code points, `compare` is code point order, and a
`Char` is one code point. `String.graphemeLength` counts what a reader sees
as characters. Case mapping and the other Unicode tables are Geng's own, at a
fixed Unicode version, so they agree on every target.

## Externs

Where Elm and Gren had kernel code, a Geng package declares what it needs
from the host with `@extern`, and implements it in an ordinary file per
language: JavaScript under `src/Ext/`, Erlang, or C.

```
@extern(js, "Time", "now")
nowWith : (Int64 -> posix) -> Task x posix
```

An extern returns a `Task` (`@externPure` marks a pure one), and the values
coming back are checked against the declared type. A module's externs decide
which targets it builds for, and `geng doc` shows them for each module.

## Packages

- A package is named by where it lives: `github.com/geng-language/url`.
- There is no registry. Packages come from git, chosen by version tags, and
  `geng.lock` records the commit of each.
- `[sources]` in `geng.toml` takes a package from a path, for working on
  one beside your project.
- `runtime` says where a program runs (`browser`, `node`, `beam`, `os`), and
  `target` what it is built to (`js`, `beam`, `native`, `wasm`).
- `core` comes with the compiler and is never listed as a dependency.
- A module of your own may have a standard module's name, `core`'s `Dict`
  or `Time` included, and your imports get yours. Only the eight default
  imports keep their names (`geng help hint imports`).

## Refinement types

A type can say which values it holds, and the compiler proves every use
keeps to it:

```geng
above : (floor : Int) -> (x : Int where floor <= x) -> Int
above floor x =
    x - floor
```

A caller must show that `x` is at least `floor`, by a test or by what it
already knows. `geng help refinements` explains what can be said and proved,
and `geng report proofs` reports what the compiler proved about a program.

## Ownership

An `Array.Builder` is written in place, so it may be used once: each step
hands on the builder the step before gave it.

```geng
import Array.Builder as Builder


squares : Int -> Array Int
squares n =
    Array.foldl (\i acc -> Builder.pushLast (i * i) acc) (Builder.empty n) (Array.range 0 (n - 1))
        |> Builder.toArray
```

A program that keeps an old builder and uses it again is refused, with where
and why. `geng help ownership` has the rules, and `geng help performance`
what each operation costs.

## Smaller rules

- No user-defined operators; the compiler defines them all.
- An `exposing` list names what it exposes or brings in. `exposing (..)` is
  refused, with the list to write instead (`geng help hint imports`).
- Arguments, fields and array elements are evaluated left to right.
- There is no REPL.

## Finding your way

- `geng doc` lists every package your project can reach; `geng doc Array`
  shows a module, `geng doc Array.map` one name, `geng doc Bits` a name
  whose module you do not know (or the modules that have one of that name),
  and `geng doc --search fold` finds names.
- `geng help` lists the topics of this guide.
- `geng help --llm` is what a language model should read first.
- Each command takes `--help`.
