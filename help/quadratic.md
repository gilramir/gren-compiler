# The quadratic shapes report

`GENG_QUAD_REPORT` has the compiler list the places where your program has
one of the shapes most quadratic code is written in.

Those shapes are few: a loop that walks, every round, what it has built so
far; a recursion that walks, at every step, what it is about to recurse
into; and a value grown twice from one version.

```
GENG_QUAD_REPORT=report.tsv geng make Main
```

The build is the ordinary one and its output is the same. The report is
written beside it, one line a place, on any target. It is appended to, so
remove the file between builds. A build that writes no program
(`--output=/dev/null`) writes no report either.

## What a line says

Each line is tab-separated: the check, the package, the module, the
definition, the row and column, and what the report saw.

```
accwalk  app  Main  distinct  29:16  walks the accumulator (array) by Array.member (along it)
```

`distinct` looks up, every round of a fold, each element in the array it is
keeping:

```geng
distinct xs =
    Array.foldl
        (\x acc ->
            if Array.member x acc then
                acc

            else
                Array.pushLast x acc
        )
        []
        xs
```

The kept array grows with the input, and so does each lookup, so a thousand
elements cost about half a million comparisons. A `Set` of what has been
seen makes it n log n.

Lines for `core` and the packages you depend on come too. Column two tells
them apart; `grep -P '\tapp\t' report.tsv` keeps your own.

## The checks

`accwalk`: a loop's accumulator walked every round, a fold's or one a
recursion hands back to itself.
  `Array.member x acc`, `Dict.count acc`, `Dict.union acc new`,
  `step i acc` where `step` sets `acc`

`rewalk`: a recursion that, at every step, walks the part it recurses into.
  `f (Cell { rest }) = length rest + f rest`

`rewalk-fold`: inside a fold's function, a walk of the collection being
folded.
  `Array.foldl (\x n -> … Array.member x items …) 0 items`

`forked`: one version of an accumulator grown twice on the same path
through a round.
  `tried = acc ++ [ x ]`, then `acc ++ more`

The detail says what kind of value is walked (`array`, `string`, `list` for
a type with one field of its own type, `tree` for more, `balanced` for a
`Dict` or `Set`) and how much of it the walk visits: all of it, `(a path)`
down one branch, which costs the depth, or `(along it)`, the collection's
length.

`Dict.union` and `Set.union` cost their first argument. Each pair of the
first is set into the second, so `Dict.union acc new` in a loop walks
everything accumulated so far, every round, and `Dict.union new acc` walks
only what is new. With the values `{}`, the two are the same set.

## What it does not name

An append onto a growing value. `acc ++ [ x ]` in a loop, or
`go rest ++ [ x ]` in a recursion, is linear on every Geng target: natively
and on JavaScript the value has room to grow into, and on the BEAM a long
array is a tree. What copies is growing one version twice, which is
`forked`.

A set the compiler writes in place. `Array.set i v acc` or `Array.update`
in a loop's own body, which the compiler writes through a transient, is
not named; the report asks the pass which sets it takes. A set in a
function the loop calls, or one whose old array is read afterwards,
copies, and is named.

It also cannot see:

- A loop over an index. `go i acc` counting up to `Array.length xs` and
  calling `Array.member` on `xs` every round is quadratic and not named.
- A walk handed in as a function. If the walk is an argument, the report
  does not know it walks.
- How big things get. It names the shape, not the size. Leading zeros, a
  ring of eight, the arms of one `when`: most of what it names in real code
  is a true shape with a small n. Of 105 lines it gave on real code, 31
  were quadratic or as deep as the input, and most of the rest were
  bounded.
- Costs that depend on the target. It says what `core`'s documentation
  says for all targets at once: `String.dropFirst` costs the string's
  length on text that is not ASCII, and `Array.set` copies natively and on
  JavaScript but not on the BEAM.

To know whether a line matters, time the program at one size and at four
times it (`geng help performance`, "How to tell").
