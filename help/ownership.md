# Ownership

A value of an affine type, such as `Array.Builder`, can be used only once,
so that Geng can always write it in place.

A value of an *affine* type can be used once. Geng's affine types are the
ones it writes in place: `Array.Builder`, and any type that holds one. A
program that writes a builder writes it in place on every path, or it does
not compile:

```geng
squares : Int -> Array Int
squares n =
    Array.foldl (\i acc -> Builder.pushLast (i * i) acc) (Builder.empty n) (Array.range 0 (n - 1))
        |> Builder.toArray
```

Each `pushLast` is given the builder the one before answered, and nothing
else holds it, so each writes into the same buffer. That is how builders are
meant to be used, and how almost all code uses them already. Code that does
not is refused, with where and why.

The short version:

1. `Array.Builder` is affine, and so is a record, custom type or container
   that holds one. A custom type that holds one says so with `@affine`; a
   record is affine when a field is.
2. A value of an affine type is *used once*: written through, stored,
   answered, or handed to a function that takes it, at most once on each
   path through the code. Before that it may be *looked at* (its length,
   an element) as often as you like.
3. A function's affine parameter only looks, unless it is marked `taken`.
   The compiler holds the body of a function written with a signature to
   what the signature says; one without a signature has what it does read
   off its body.
4. Everything else is shared freely, as it always was: `Array`, `Dict`,
   `String`, records of them. Geng still writes those in place when it can
   prove no one else holds them, but that is a speed, never a rule.
5. Generic code that keeps a value twice cannot be given an affine one.
   Nothing about it is written; the compiler reads it off the code.
6. Reading a builder inside a closure that a fold runs, and reading an
   element without taking it out, are *borrowing*, and allowed. Nothing
   about borrowing is written either.
7. A refused program gets an `OWNERSHIP` error naming where the value was
   used up and where it was used again, and what to write instead.

## Why

A builder is a mutable buffer behind a pure interface. Two builders made
from one cannot both write the same buffer. Without the rule, keeping an
old builder around would either give a wrong answer or need a copy, and a
refactor that kept one could make a hot loop copy on every step without a
word. Because every program is checked, a write to a builder is a store
into its buffer and nothing else.

Most code already uses builders once. Of 157 writes to a builder in the
code Geng builds, outside test suites, 146 needed no annotation. The rest
are a handful of shapes, each with a local rewrite (below). Writing every
builder in place, with no record of what each write replaced, makes
builder-heavy code 1.1 to 2.1 times faster, and `Builder.set` costs 3.8 to
3.9 ns instead of 4.8 to 5.1.

## Writing affine code

**A fold, a loop, a pipeline.** Hand each step the builder the step before
answered, and use it nowhere else:

```geng
render : Array Line -> Builder Line -> Builder Line
render lines out =
    Array.foldl Builder.pushLast out lines
```

**Look first, then write.** Reads of a builder are not uses, as long as
they happen before it is written:

```geng
appendIfRoom : Line -> Builder Line -> Builder Line
appendIfRoom line out =
    if Builder.length out < 80 then
        Builder.pushLast line out

    else
        out
```

**Each branch uses it once.** A `when` or an `if` may use a builder in
every branch, once each:

```geng
step : Maybe Int -> Builder Int -> Builder Int
step m acc =
    when m is
        Just x ->
            Builder.pushLast x acc

        Nothing ->
            Builder.pushLast 0 acc
```

The same step written as
`m |> Maybe.map (\x -> Builder.pushLast x acc) |> Maybe.withDefault (Builder.pushLast 0 acc)`
is refused: `withDefault`'s argument is computed before it is called, so
both pushes happen, from the same builder (the error is below).

**A function that takes the builder says `taken`.** An affine parameter is
looked at by default. One the function writes, stores or answers is marked,
so its caller knows it cannot use the builder after the call:

```geng
addLines : Array Line -> (taken b : Builder Line) -> Builder Line
addLines lines b =
    Array.foldl Builder.pushLast b lines


lineCount : Report -> Int
lineCount report =
    Builder.length report.lines
```

`taken` goes in the place a refinement's name goes, and a refinement may
still talk about the parameter after it is taken, since refinements are
checked and erased:

```geng
setLine : (i : Int where 0 <= i && i < Builder.length b) -> Line -> (taken b : Builder Line) -> (r : Builder Line where Builder.length r == Builder.length b)
```

This signature does not compile yet: `Builder.length` is not a measure a
refinement outside `core` may read.

`taken` is written on an argument of a function's own signature, top-level
or in a `let`, and nowhere else: not on the result, which is the function's
to give, and not on a callback's argument, which is worked out from the
function that calls it. It is only a word before a name, so
`(taken : Int where 0 <= taken)` still names an argument `taken`. The older
spelling `moved` before a name is an error that says to write `taken`.

`taken` on a type that is not affine is an error: sharing an `Array`
changes nothing for the caller, so the mark would say nothing. There is no
word for "only looks", and nothing is written at the call: the error says
where a value was taken, the first time it matters. Note that this is the
other way round from Rust, where an unmarked argument is moved and a borrow
is `&`.

The marks belong to a signature, so a function written without one is held
to nothing: what it does with each parameter is worked out from its body,
as a lambda's is. A function with a signature is held to it. An affine
parameter it takes and does not mark, one it marks and only looks at, and
`taken` on a type that is not affine are each an error at the function, not
at its callers. A type parameter is not affine, so `taken` on one is an
error too; what generic code may do with a builder it is given is worked
out from its body.

**A type that holds a builder.** A record holding one is affine with no
declaration, field by field: one affine field may be written and another
read, and the plain fields read freely. Taking a record, or one of its
affine fields, takes the builders and nothing else, so a plain field may
still be read afterwards. Below, `r.title` is read after `r.lines` was
taken:

```geng
finish : Array Line -> (taken r : Report) -> { title : String, lines : Array Line }
finish more r =
    let
        lines =
            Builder.toArray (addLines more r.lines)
    in
    { title = r.title ++ "!", lines = lines }
```

A record's fields are evaluated in the order they are written, whatever
they are called, so a field that reads a builder and a later field that
takes it are judged in the order you read them. The bindings of a `let` are
the same: one that does not use another runs in the order it is written,
so a binding that reads a builder may come before one that pushes to it,
whatever either is called.

```geng
type alias Screen =
    { rows : Builder (Builder Int)
    , extent : Builder Int
    , base : Int
    }


setExtent : Int -> Int -> (taken s : Screen) -> Screen
setExtent y n s =
    { s | extent = Builder.set (s.base + y) n s.extent }
```

A custom type that holds one is declared so, as `@prim` and `@extern` are
declared:

```geng
@affine
type Document
    = Document { title : String, body : Builder Line }
```

`@affine` goes on a custom type only. A record type alias is affine by its
fields already, so `@affine` on one is an error. A type takes one
attribute, so an `@affine` type cannot also `@derive(...)` today.

**Matching one.** A pattern's names are parts of what it matched, as a
record's fields are: reading through them only looks at the value, taking
one takes that part, and a constructor's fields are each a part of their
own. So a function that reads a `Document` through its constructor needs
no `taken`, one that builds a new `Document` from the parts takes it, and
taking `d.body` and then `d` itself is the value used twice:

```geng
title : Document -> String
title (Document d) =
    d.title


retitle : String -> (taken doc : Document) -> Document
retitle t (Document d) =
    Document { d | title = t }
```

An `as` name is the whole of what the pattern matched, so
`({ lines } as report)` taking `lines` and then `report` uses the builder
twice.

**A helper in a `let`.** A function a `let` binds is held to the same
rules as a top-level one: a local that only looks at a record holding a
builder does not take it. One limit: a local without a signature is
generic, and `\r -> r.count == 0` makes `count` a `number`, which `==` is
handed through an instance the checker cannot see, so the local is taken to
take the whole record. A signature, `isEmpty : { r | count : Int } -> Bool`,
says what it is.

**A builder of builders.** Take a row out to write it with
`Builder.update`, which hands the row to your function and puts back what
it answers. Do not `get` a row and `set` it:

```geng
blankCell : Int -> Int -> Screen -> Screen
blankCell y x s =
    { s | rows = Builder.update y (Builder.set x 0) s.rows }
```

`Builder.swap` takes an element out and puts another in its place, and
answers both, for when the element must travel further than a function.

To move rows within the builder, turn them with `Builder.rotate`: each row
stays in one place, and the one that leaves one end of the run comes in at
the other, so a region of a screen scrolls with nothing left behind.
`Builder.moveWithin` moves a run too, but needs a value to put where the
rows were.

```geng
scrollUp : Int -> Int -> Screen -> Screen
scrollUp top bottom s =
    { s | rows = Builder.rotate top (bottom + 1) 1 s.rows }
        |> clearRow bottom
```

## What is refused, and what to write instead

Each of these is a shape found in real code.

- `{ a = Builder.pushLast 1 b, c = Builder.pushLast 2 b }`: two builders
  are written from one. Build one, then the other; or copy first with
  `Builder.copy`.
- `Maybe.withDefault (Builder.pushLast 0 acc)` beside
  `Maybe.map (\x -> ... acc)`: the default is computed whichever is used.
  Write a `when` with one use in each branch.
- A parser whose payload holds a builder: backtracking keeps the state it
  may go back to. Keep an `Array` in the payload.
- `let line = eraseLine t in if ... then line else use t`: the `let` runs
  whichever branch is taken. Move the `let` into the branch that uses it.
- `let sh = m.session in if ... then pass m else { m | session = { sh | term = ... } }`:
  a name bound to a part of a record takes that part when the `let` runs,
  on the path that hands `m` on whole too. Write the part where it is used,
  `{ m | session = { m.session | term = poke m.session.term } }`, which
  takes only the fields it keeps.
- `putBack x (update p f t.screen.rows) t`: `t` is passed on with its
  `rows` taken out. Put the field back with a record update first.
- `holeRow = Builder.empty 0` used from many places: a top-level builder is
  shared by every use. Make it at each use: `holeRow {}`.
- `pair b` where `pair v = { x = v, y = v }`: generic code keeps the value
  twice. Use a function that keeps it once.
- `Array.sortWith compare rows` on an `Array (Builder Int)`: the sort keeps
  an element in two places while it merges. Sort the indexes instead,
  comparing the rows they point at, and read the rows in that order.
- `Array.remove 2 rows` on an `Array (Builder Int)`: it takes the array
  once for each part it keeps, and the compiler cannot prove the parts do
  not overlap. `splice`, `popLast` and the other splitters are refused for
  the same reason. Keep the rows in a `Builder`, and move them with
  `Builder.rotate` or `Builder.swap`.
- `Builder.fill 0 50 (blankRow {}) rows`, `Array.repeat 50 (blankRow {})`:
  one row is stored in every slot, so a write through one would be read
  back from all of them. `Builder.copyWithin`, which leaves what it copied
  where it was, and `Builder.moveWithin`, which fills the slots it leaves,
  are refused too. Make each row with
  `Array.initialize 50 0 (\_ -> blankRow {})`; move rows with
  `Builder.rotate` or `Builder.swap`; or keep a grid's cells in one
  builder, a row at an offset, where `fill` and `copyWithin` of `Int`s are
  what they look like.

## Borrowing

Two things that look like a second use are only looks: reading a builder
inside a closure that a fold runs many times, and reading an element of a
builder of builders without taking it out. They are *borrows*, and allowed:

```geng
checksum : Screen -> Int
checksum s =
    Array.foldl (\y sum -> sum * 31 + Builder.length (rowAt y s)) 0 (Array.range 0 23)


rowAt : Int -> Screen -> Builder Int
rowAt y s =
    when Builder.get (phys s y) s.rows is
        Just r ->
            r

        Nothing ->
            blankRow {}
```

A borrow may be read, and handed to a function that only looks at it, as
often as you like. It may not be written, stored or answered beyond the
function it came from, and the builder it came from may not be written
while the borrow is still used. `rowAt` answers a borrow of `s`, so its
caller holds the same promise. The closure in `checksum` only reads `s`,
and `Array.foldl` runs it and does not keep it, so it may run once a row.

**A task's next step runs once.** A function handed to `Task.andThen`,
`Task.onError` or `Task.map` may take a builder it captures, since the task
runs it at most once:

```geng
-- accepted: the step takes `b`, once
Task.succeed 1
    |> Task.andThen (\n -> Task.succeed (Builder.length (Builder.pushLast n b)))
```

The task holds the step, though, and a task can be run twice, so a task
built from one is used once too: `Task.map2 (+) step step` is refused, and
so is a record of functions holding a builder called twice. A function you
write that calls its callback at most once, and does not store it, is read
off its body the same way.

**Nothing about this is written.** Whether a function keeps the function
you give it, and whether it answers a borrow of an argument, are read off
its body. `geng generate docs` writes both into the documentation, and
`geng package diff` compares them between versions (see "In a package"
below). So `rowAt`'s signature above is all you write, and the first time
you try to write the row it answers, the error says it is a borrow of `s`.

**A callback's argument.** A function you give to `Array.findFirst`, `any`
or `all` is given a borrow of each element, since `findFirst` answers the
element it handed over and the others keep theirs: it may look, and not
write. A function given to `Maybe.map` or `Result.map` is given the value
itself, since `map` hands it over and keeps nothing, so it may take it:

```geng
-- accepted: the callback only looks at each row
Array.findFirst (\row -> Builder.length row > 80) rows


-- accepted: Maybe.map gives its contents away
Maybe.map Builder.toArray maybeRow


-- refused: findFirst keeps the row it hands over, and this writes it
Array.findFirst (\row -> Builder.length (Builder.pushLast 0 row) > 80) rows
```

Which a function does is read off its body, like the rest, and written into
the documentation by `geng generate docs`.

`Array.map` and `Array.foldl` lend each element too, since the array they
read still holds it. So `Array.map Builder.toArray rows` on an
`Array (Builder Int)` is refused, and so is a fold step that stores an
element it was handed. Rows that are taken one by one are kept in a
`Builder` and taken with `Builder.update` or `swap`.

`Array.get`, `Array.first`, `Array.findFirst` and `Builder.get` answer a
borrow the same way when their elements are affine, so they work on an
`Array (Builder Int)`, and `Array.get` on an `Array Int` is what it always
was.

**A borrow handed through `Maybe.map`.** `Maybe.map` takes its `Maybe` only
to hand what is in it to your function, so when what you give it is a
borrow, your function is lent the borrow instead, and may look:

```geng
-- accepted: the row is only looked at, and an Int comes back
Maybe.map Builder.length (Array.get 0 rows)


-- refused: the function answers the row, so the result would hold it
Maybe.map identity (Array.get 0 rows)


-- refused: the function writes the row it is lent
Maybe.map (\row -> Builder.pushLast 0 row) (Array.get 0 rows)
```

This holds for any function that takes a value only to hand it to a
callback, once, as `Maybe.map`, `andThen`, `map2` and `map3` do, and `|>`
and `<|`, yours among them. It does not hold for `Result.map`, which keeps
the error it is handed. Such a function's documentation says "takes `x`
only to hand it to its 1st argument". Your function must take exactly the
arguments it is handed, so that it does not answer a function still waiting
for more, and must answer a value that can hold nothing written in place
and no function: an `Int`, a `Bool`, a `Bytes`. A value of your own handed
to `Maybe.map` is still taken.

**Getting a copy out.** `Builder.toArray` takes the builder and answers its
own buffer as an array, with no copy, so it cannot be given a borrow. Two
functions only look, and copy:

```geng
-- the first `extent` cells of a row that stays in the screen
scrolledOff : Int -> Screen -> Array Int
scrolledOff extent s =
    Builder.slice 0 extent (rowAt 0 s)


-- two builders from one starting point, each written its own way
variants : Builder Int -> { a : Builder Int, b : Builder Int }
variants b =
    { a = Builder.pushLast 1 (Builder.copy b), b = Builder.pushLast 2 b }
```

`Builder.slice from to b` answers a fresh array of the elements from `from`
up to `to`, with `Array.slice`'s arguments, so a negative index counts from
the end. `Builder.copy b` answers a second builder with its own buffer.
Each costs O(n) in what it copies, and leaves `b` as it was. Neither copies
an element itself, so on a builder of builders a copy would share its rows,
and both are refused there, as `Array.sortWith` is.

`Builder.appendSlice from to source b` is
`Builder.append (Builder.slice from to source) b` with no array made
between them: `source` is only looked at, and `b` is written. It is how a
row that stays in the screen is copied onto a page:

```geng
page : Builder Int -> Screen -> Builder Int
page cells s =
    Builder.appendSlice 0 (extentAt 0 s) (rowAt 0 s) cells
```

It copies as `slice` does, so it is refused on a builder of builders too.

## Errors

The errors take the form the refinement errors do:

```
-- OWNERSHIP ----------------------------------------------------- src/Main.geng

`acc` is a Builder, which is written in place, so it can be used once. Here a
function captures it, and it is used again:

20|         |> Maybe.map (\x -> Builder.pushLast x acc)
                         ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

21|         |> Maybe.withDefault (Builder.pushLast 0 acc)
                                                     ^^^

A function takes what it captures when it is made, whether or not it is ever
called.

Hint: hand it to the function as an argument where the function is called.
```

```
-- OWNERSHIP ----------------------------------------------------- src/Main.geng

`b` is a Builder, which is written in place, so it can be used once. It is used
here:

16|             Builder.pushLast 1 b
                                   ^

and read again after that, here:

18|     Builder.length written + Builder.length b
                                                ^

It may be looked at only before it is used. Read it first, or read what the use
answered.
```

A value of a record that holds several builders, used twice, is one error
naming each. A function that uses its builder twice is refused where it
does, and not again at each of its callers, nor where a caller hands it a
record that holds a function. An error whose use is a `let` binding a part
of a value, `sh = m.session`, says so, and says to write `m.session` where
`sh` is used.

## In a package

How a function treats what it is handed is part of its interface, whether
you wrote it (`taken`, `@affine`) or the checker read it off the body. Each
exposed function's facts go into its documentation, and changing one is a
semver change, worked out by `geng package diff`, `bump` and `validate` as
a refinement's is. Every fact limits what a caller may do, so a version
that gains one is MAJOR and one that loses it is MINOR:

| fact | in the documentation |
|---|---|
| a parameter that is a value, of an affine type or a type variable, is taken (`taken`, or read off a generic body) | ``takes `acc` `` |
| a callback is kept after the call returns | ``keeps `fn` after it returns`` |
| the result is a borrow of an argument | ``answers a borrow of `array` `` |
| a value of a type parameter may be kept twice | `may keep a value of type a twice` |
| a callback is lent an argument it may only look at | ``lends `fn` its 1st argument to look at`` |
| a callback may run more than once | ``may call `fn` more than once`` |
| a type is `@affine` | the type, printed `@affine type Token` |

`geng generate docs` writes them into `docs.json`, beside each value's
signature, as an `ownership` list naming each parameter by its index and
its name; a function none of them holds of has no list. `geng package diff`
prints them under each signature it shows, and says why a change has its
magnitude:

```
      - apply : (Basics.Int -> Basics.Int) -> Basics.Int
      + apply : (Basics.Int -> Basics.Int) -> Basics.Int
        -- may call `fn` more than once
        It may now call `fn` more than once, which asks more of a caller.
```

Since the checker reads the facts off the bodies, a new body can change one
with no change to a signature, and so can a new compiler whose rules are
sharper. `diff` checks both versions with the compiler you run, so a change
it reports is one the code made. A fact is matched by its parameter's
place, so renaming a parameter changes nothing.

A type that becomes affine, because a field became a builder, makes every
function taking it look by default, and each body that takes it refuses to
compile until its signature says `taken`.

## On each target

Natively and on JavaScript, an affine builder is a buffer written in place
with no record of what each write replaced and no copy. On the BEAM a
builder is a persistent tree, which is correct whatever the checker says,
so the checker gains nothing there and costs nothing. The rules are the
language's, not a target's: a program refused natively is refused on the
BEAM too.

See `geng help memory` for how builders fit with the rest of Geng's memory
model, and `geng help refinements` for the refinements `taken` sits beside.
