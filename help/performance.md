# Keeping Geng programs linear

Most slow Geng code is quadratic through a few common mistakes; this page
shows what each costs on each target and what to write instead.

A program is *linear* when twice the input costs about twice the time. One
that is *super-linear*, quadratic or worse, hides well: at a hundred items
nobody notices, at a thousand it is a second, and at ten thousand it is a
minute. `geng fmt` had a dozen such places. Each was a few lines that
looked harmless, and most of them were the same few mistakes. The examples
below are real ones, from the formatter and the compiler.

The short version:

1. Growing an `Array` one element at a time is linear on every target, as
   long as, natively and on JavaScript, no array is extended twice. Build it
   whole, or use `Array.Builder`, to be linear everywhere whatever the loop
   does. A `String` grown at either end is linear on every target.
2. Every binding in a `let` is computed, whether it is used or not.
3. Do not look at everything before an item, for every item.
4. Do not recompute a summary of a whole collection after changing one part
   of it.
5. Do not make data, or recursion, as deep as the input is long.

## How to tell

Time the program at one size and at four times that size. Linear code
takes about four times as long; quadratic code takes about sixteen. Use
sizes large enough that the run takes a second or more, or start-up will
hide the difference.

Before you time anything, the compiler can point at the shapes these
mistakes are written in: `GENG_QUAD_REPORT=report.tsv geng make Main` lists
each loop that walks what it has built, and each recursion that walks again
what it is walking (`geng help quadratic`). It is a reading list, not a
verdict: most of what it names is fine because the collection is small.

Then profile it. On the JavaScript target, `node --cpu-prof` writes a
profile any Chromium-based browser's dev tools can open. The signature of
the first mistake below is plain to see: `Array.pushLast`, `Array.pushFirst` or `Array.append` near the top
(natively and on JavaScript, the helper `_Arr_append`), called from a
function named like `foldlHelp`, and a large share of the time in the
garbage collector.

## 1. Growing an array one element at a time

`Array` is immutable: `Array.pushLast x array` answers a new array, and
`array` is unchanged. What that costs depends on the target, and this is
where Geng's targets differ most.

| target | what an `Array` is | a push in a loop |
|---|---|---|
| native | a slice: a view over a buffer that can have room past its end | linear, if each version is pushed onto once |
| JavaScript | a JS array, or a slice over one | linear, if each version is pushed onto once |
| BEAM | an Erlang tuple, or a persistent tree once a long one has grown | a copy of a few nodes, so linear, whatever else the loop does |

`Array.Builder` is linear on all three whatever the loop does.

Shape by shape, for a loop of n steps over an array as long as its input:

| what the loop does | native | JavaScript | BEAM |
|---|---|---|---|
| pushes at the end onto what the step before answered: `pushLast`, `acc ++ [ x ]` | linear | linear | linear |
| pushes at the front: `pushFirst`, `[ x ] ++ acc` | linear | linear | linear |
| walks by `popFirst` or `dropFirst 1` | linear | linear | linear |
| pops the last element, changes it and pushes it back, in one `when` | linear if the compiler rewrites the loop, else quadratic | the same | linear |
| drops the last element in one step and pushes in the next | quadratic | quadratic | linear |
| pushes twice onto one version and keeps one by a branch that reads neither (a *fork*) | linear: each push is moved into its branch | linear | linear |
| pushes twice onto one version and reads both, or keeps both | quadratic | quadratic | linear |
| sets one element at a time | quadratic, unless the loop sets its own array (below) | the same | a few nodes a step: n log n |
| inserts or removes one element at a time, away from the ends | quadratic | quadratic | quadratic |
| `Array.Builder`, each builder used once | linear | linear | linear |
| `Array.map`, `keepIf`, `foldl` and the other whole-array functions | linear | linear | linear |

The sections below say why each row is what it is.

### Native and JavaScript: a slice

An array made whole (a literal, `Array.map`, `Builder.toArray`,
`Array.set`) has exactly its elements. The first push onto it copies them
into a buffer with room for about as many again, and answers a view of the
buffer. The buffer remembers how far it has been written, and a later push
writes in place when the array it is given *ends where the buffer's written
part ends*. Otherwise it copies, as the first push did.

```geng
squares : Array Int -> Array Int
squares numbers =
    Array.foldl (\n acc -> Array.pushLast (n * n) acc) [] numbers
```

Each step pushes onto the array the step before answered, which ends where
the buffer does, so all but a logarithm's worth of the pushes write in
place. 1,024,000 pushes take 0.06 s natively and 0.13 s on node, about
what an `Array.Builder` takes.

Nothing can see this. `acc` is still there with its own length, and an
older version of the array never sees an element pushed after it was made:
the rule only writes past the end of every version that exists.

The same rule covers the other ways of growing:

- `Array.pushFirst x acc` writes in place at the buffer's front, so a loop
  that prepends is linear as well.
- `a ++ b`, `Array.append` and `Array.prepend` write `b` past `a`'s end
  when `a` ends where its buffer's written part ends, or `a` before `b`'s
  start when `b` starts at its buffer's front. `acc ++ [ x ]` in a loop is
  a push.
- `Array.slice`, `takeFirst`, `takeLast`, `dropFirst`, `dropLast`,
  `popFirst` and `popLast` answer a view without copying, so a loop that
  walks an array by `popFirst` is linear too.

*Extending one version twice.* Only the first push onto a version can
write past its end; a second push onto the same version finds the room
taken and copies. The common shape is a step that makes two arrays from
one and keeps one:

```geng
-- Linear: each push is read only by the branch that keeps it.
step x acc =
    let
        withX =
            Array.pushLast x acc

        withMarker =
            Array.pushLast marker acc
    in
    if isMarked x then withMarker else withX
```

The compiler moves a `let` binding that only one branch reads into that
branch, so this step runs one push and is linear on every target. Without
the move both pushes would run on every step and one of them would copy,
whichever ran second: 27.6 s for 80,000 steps on node, where the step
above takes 0.07 s. Renaming the bindings changes which one copies, not
whether one does.

What stays quadratic natively and on JavaScript is a step that needs both
arrays: one that reads both before it decides
(`if Array.length withMarker > limit then withX else withMarker`), or keeps
both. Then the copy is what the second version costs. Decide first and push
once:

```geng
step x acc =
    Array.pushLast (if isMarked x then marker else x) acc
```

*What the compiler does not move.* A binding stays where it is written
when evaluating it might write a `Debug.log` line, since moving it could
drop the line: one with a `Debug.log` in it, one that calls a function with
a `Debug.log` in it, and one that calls, or hands on, a function it was
given, whose body the compiler cannot see. A step whose push is one of
those is quadratic again, and the commonest way to get there is to debug
it:

```geng
-- Quadratic while the log is here: withMarker is not moved.
withMarker =
    Array.pushLast (Debug.log "marker" marker) acc
```

On node this step takes 28 s for 80,000 steps where it took 0.07 s.
Natively the compiler happens to take the log out of the push before it
moves it, and the step stays linear; do not count on that. Give the log, or
the call of a function you were handed, its own binding, and let the
pushes read it:

```geng
step f x acc =
    let
        logged =
            Debug.log "marker" (f x)

        withX =
            Array.pushLast x acc

        withMarker =
            Array.pushLast logged acc
    in
    if isMarked x then withMarker else withX
```

`logged` stays and writes its line on every step; the pushes move.

A parser's `oneOf` is the common place for this: each alternative is built
before the parser runs, so a
`Parser.succeed (Parser.Loop (Array.pushLast item acc))` in two
alternatives pushes onto `acc` twice whichever matches (see "A parser that
builds an array", below).

*Pop and push again* is the other case. `Array.popLast acc` answers a view
that ends before the buffer's written part does, so a push onto it copies.
The compiler rewrites one form of it, in a loop of the kind it looks at
(below): a `when` on `Array.popLast` whose `Just` branch pushes onto
`initial`. The push is then a write of the last slot, in place:

```geng
-- Glue each comment to the line before it. Linear: rewritten.
step line acc =
    when Array.popLast acc is
        Just { last, initial } ->
            if isComment line then
                Array.pushLast (last ++ line) initial

            else
                Array.pushLast line acc

        Nothing ->
            [ line ]
```

Rewritten, 1,024,000 lines are glued in 0.066 s natively and 0.18 s on
node. On the BEAM no rewrite is needed (below), and the loop takes 0.87 s.

*The loops the compiler rewrites.* A top-level function that calls itself,
or one of `Array.foldl`, `Array.foldr`, `Array.indexedFoldl`,
`Array.indexedFoldr`, `Dict.foldl` and `Dict.foldr` given a lambda or a
function, where one parameter is an `Array`, or a record with an `Array`
field, and the function answers that same type. The array, or the record,
may also be inside `Ok` or `Just`, when the loop answers that same `Result`
or `Maybe`, matched with a `when` or grown through `Result.map` or
`Result.andThen` (or `Maybe`'s). Inside the loop the array may only be
popped and pushed back as above, what the pop left read by `Array.get`
before the push; grown at the end; set or updated; read by `Array.get` and
`Array.length`; and handed back to the loop or answered. The compiler does
not rewrite a loop defined in a `let`, a `String.foldl` or a `Parser.loop`
step, or a loop that hands the array to a function or captures it in a
lambda.

The write changes a slot `acc` still holds, so the rewrite needs one more
thing: nothing after a push onto `initial`, and nothing after the `when`,
may read `acc`, except its `Array.length` (or, for a record, its other
fields). The `else` branch above may use `acc`, because it never pushes
onto `initial`. Where that does not hold, the loop is not rewritten and
copies at each step.

Nor is a loop that drops the last element in one step and pushes in the
next. For either, keep the element under construction out of the array:
carry it beside the array in the accumulator, and push it once it is
finished:

```geng
step line acc =
    if isComment line then
        { acc | current = acc.current ++ line }

    else
        { done = Array.pushLast acc.current acc.done, current = line }
```

Where they are not rewritten, these shapes copy at every step, and on node
below 16,000 elements they cost up to three times what they did when every
push copied (0.68 s against 0.18 to 0.24 s at 16,000).

*What a slice costs.*

- *Memory.* A buffer grown by pushing has up to as much room again as it
  has elements, until it is collected.
- *A view keeps its whole buffer alive.* Three elements sliced off a
  million keep the million in memory while the three are. Geng copies
  instead of making a view when the view would hold less than a quarter of
  the buffer, or only a few elements, so a view keeps at most about four
  times what it holds alive. That copy is also what keeps a `dropFirst`
  walk linear: the copies shrink by a quarter each time.
- *`Array.set`, `insert` and `remove` copy.* A slot inside an array may be
  read by another version, so a slice cannot write there. The one
  exception is a loop that sets, updates and reads elements of the array it
  hands back to itself, in its own body, and keeps no older version:
  natively and on JavaScript the compiler writes it in place. A loop that
  hands the array to another function to set it copies it every step;
  build the result with `Array.map`, `Array.indexedMap` or a `Builder`
  instead, which is in place however the loop is written.

### The BEAM: a tuple, or a tree

On the BEAM an array made whole (a literal, `Array.map`,
`Array.initialize`, `Builder.toArray`, an array from Erlang code) is a
tuple, which cannot be written after it is made.

Once an array is at least 64 elements long, the first push, `set` or step
of a walk turns it into a *persistent tree*: 32 elements to a node, as
Clojure's vectors and Elm's `Array` are, with a start offset so that it
grows and shrinks at the front as well as the end. A push or pop at either
end, or a `set`, then copies one path from the root, a few nodes however
long the array, and leaves every older version as it was. Nothing can see
the change: a tree and a tuple answer the same for everything.

So on the BEAM every way of growing an array one element at a time is
linear, whatever the loop looks like: at the end or the front, in a `let`
loop or a `String.foldl` or a `Parser.loop` step, handed to a function each
step or not. So are the shapes that are quadratic natively and on
JavaScript, since an old version is never written: two pushes onto one
version, and a drop in one step with a push in the next. Each of fifteen
shapes of loop grows 1,024,000 elements in 0.28 to 0.87 s; a walk by
`popFirst` over 1,024,000 takes 0.48 s; and 80,000 steps of either forked
shape take 0.03 s.

*What it costs.*

- *Reads.* Reading a tree costs about what reading a tuple does: `get`,
  scattered `get`s and a fold over a grown array are within a few percent
  of the same over a tuple.
- *Short arrays are tuples.* An array shorter than 64 elements is always a
  tuple, and so is one shorter than the longest array pattern in the
  program, so a `when xs is [ a, b, c ]` only ever meets a tuple.
- *A one-off slice of a long tuple.* A slice that drops a few elements from
  a long array made whole turns it into a tree, which costs about a third
  more than a copy would (+37% at 4,096,000); one that drops more than 32
  copies its range. `Array.intersperse` is about a third slower for the
  same reason.
- *Inserting or removing in the middle copies*, as on every target.
- *`Array.Builder` is the same tree*, and so is what `Array.map`,
  `Array.sort` and the other whole-array functions build into, with the
  leaf being written held apart so that a run of writes in order copies one
  path per 32 of them. A sort of 4,096,000 random elements takes 21 s.
- *An array that leaves Geng is a tuple.* Erlang code an extern calls gets
  a tuple, flattened from the tree if need be, as a `String` is flattened
  to a binary, except at a type variable, where a value is passed as it
  is.

### What to write, on any target

If code is meant to run on every target, or you want it linear whatever
the compiler does, use one of these.

*A whole-array function*, when each element depends only on the input
element:

```geng
squares numbers =
    Array.map (\n -> n * n) numbers
```

`Array.map`, `Array.indexedMap`, `Array.map2`, `Array.keepIf`,
`Array.mapAndKeepJust` (map and drop the `Nothing`s), `Array.flatten`,
`Array.slice`, `Array.takeFirst` and `Array.dropFirst` each go over the
array once, on every target.

*An `Array.Builder`*, when the loop really is sequential, each step
depending on what came before:

```geng
import Array.Builder as Builder

runningTotals : Array Int -> Array Int
runningTotals numbers =
    let
        step n acc =
            { total = acc.total + n
            , built = Builder.pushLast (acc.total + n) acc.built
            }
    in
    Array.foldl step { total = 0, built = Builder.empty (Array.length numbers) } numbers
        |> .built
        |> Builder.toArray
```

A `Builder` is changed in place, so use each one once: pass it on to the
next step and do not read the old one again. The compiler refuses a program
that uses an old builder again (`geng help ownership`). `Builder.empty`'s
`Int` is a hint of the final length; it is not a limit.

*Examples from `geng fmt`.* These were measured when a push copied on
every target, which is still what a portable loop must assume. A chain of
64,000 `+` operators, one a line, took 28.0 s to format once. Three folds
pushed onto an array: the precedence groups of the chain, once while
reading it and once while laying it out, and the trailing-comment split
below. With a `Builder` in the first two and slices in the third it took
2.4 s. A `let` of 16,000 definitions took 7.5 s, 41% of it in pushing each
finished output row onto an array; with a `Builder` it took 3.8 s.

The trailing-comment split pushed onto the front of an array in an
`Array.foldr`. A search and two slices replaced it, which is linear on
every target:

```geng
trailingStart =
    when Array.findLast (\c -> not (isCommentNode c)) children is
        Just found ->
            found.index + 1

        Nothing ->
            0

front =
    Array.takeFirst trailingStart children

trailing =
    Array.dropFirst trailingStart children
```

*A step that only adds to the end.* Many folds take each input item and
push what it becomes, and nothing else: the step never reads the
accumulator. Then the step does not need the accumulator at all. Write a
function from one item to what it adds, and let one function do the
collecting, once:

```geng
-- Before: each step is handed every node so far, and pushes onto it.
folderInsertField : Field -> Array Node -> Result String (Array Node)
folderInsertField field acc =
    insertField field
        |> Result.map (\node -> Array.pushLast node acc)

-- After: each step answers what it adds.
insertField : Field -> Result String Node
```

Natively and on JavaScript the shape before is linear only because each
version is pushed onto once, and it hands an array to every step. `core`'s
`Result.sequenceMap` is the collector for a step that can fail and adds
one element: it applies the step to each item, stops at the first `Err`,
and collects the rest in a `Builder`. For a step that adds several, answer
an `Array` and `Array.flatten` what it collects. Moving fifteen of the
formatter's folds onto collectors like these took a call of 64,000
arguments on one line from 72 s to 3.7 s, and a record of 64,000 fields
from 24 s to 6.6 s, when every push copied.

*Linear is not the end of it.* A first version of one collector made three
passes: `Array.map` of the step over the input, `Array.findFirst` for an
`Err`, and `Array.mapAndKeepJust` for the values. Each pass is linear, but
together they made a `when` of 16,000 branches take 5.0 s and 960 MB where
the quadratic fold had taken 3.9 s and 400 MB. One `Array.foldl` into a
`Builder` sized to the input takes 3.8 s and 383 MB. Measure a rewrite
against what it replaces, at the sizes that matter, and not only for its
growth.

*A parser that builds an array.* Inside a `Parser.loop` there is one more
catch: the parser's combinators are values, built before they run, so
whatever a `Parser.succeed` is handed is computed when the `oneOf` holding
it is *built*, on every pass of the loop, not when that branch matches.

- An array pushed in two alternatives is pushed twice per step, which is
  the forked version above, quadratic natively and on JavaScript. Put each
  push behind the token that picks its branch:
  `Parser.chompChar ',' ... |> Parser.map (\_ -> Parser.Loop (Array.pushLast item acc))`.
- `Parser.succeed (Parser.Done (Builder.toArray b))` turns the builder into
  an array whichever branch matches, and the next push then has to copy the
  builder. Measured on 40,000 declarations, when a push copied: 9.7 s
  written that way, 0.9 s with the conversion behind the token that ends
  the loop.

On the BEAM both are linear, since a push onto an old version leaves it
intact, but the second still costs a conversion at every step.

A plain run of items needs no loop: `String.Parser.many item` collects
every item until one fails without chomping, in a `Builder`, and
`String.Parser.sequence` does the same between a start, separators and an
end.

### A `String`

A `String` grown a piece at a time is linear on every target, at either
end: `acc ++ piece`, `piece ++ acc`, `String.pushLast` and
`String.pushFirst`. Natively a string is bytes in a buffer with room at the
front and at the back, and an append writes into whichever room the
operand borders. On node a string is V8's, and a concatenation makes a
rope. On the BEAM a string is a binary, which the VM extends in place at
the end; a string grown at the front is kept in two parts, the front
reversed, which are read in place, and joined only by what reads the whole
string, a fold or a conversion to bytes. 4,096,000 one-character appends
take 0.08 to 0.09 s natively, about 0.33 s on node and 1.35 to 2.0 s on the
BEAM, at either end.

The rule natively and on the BEAM is the slice's: an append writes in
place only onto the latest string grown from a buffer, so appending twice
to one version copies the second time, and a loop that does it every step
is quadratic. `String.join ""` of an array of pieces is linear everywhere
and is the plainest way to build a string from many.

## 2. A `let` computes every binding

Geng is strict: everything in a `let` is computed before the body runs,
including what only one branch of the body reads.

```geng
classify comment before =
    let
        -- A fold over every sibling before the comment.
        lastCodeRow =
            Array.foldl (\n acc -> max acc (lastRow n)) -1 before
    in
    if isBracketContainer then
        bracketRole comment

    else if row comment > lastCodeRow then
        LeadsLine

    else
        TrailsPrevious
```

Here the fold runs for the bracket case too, which never reads it. The
formatter's comment classifier had about a dozen such bindings, three of
them folds over every earlier sibling. It ran once for every sibling of
every comment, so each of those folds made the comments of one body
quadratic.

*What to write instead.* Make the binding a function, and call it where it
is needed. A `{}` argument is the usual way to say "this takes nothing; it
is only delayed":

```geng
    let
        lastCodeRow {} =
            Array.foldl (\n acc -> max acc (lastRow n)) -1 before
    in
    ...
    else if row comment > lastCodeRow {} then
```

That, together with the next two fixes, took 4,000 line comments in one
function body from 4.65 s to 0.50 s.

The same applies to arguments: `f (expensive x)` computes `expensive x`
before `f` starts, whether `f` looks at it or not.

## 3. Looking at everything before an item, for every item

A loop that, for each item, folds or searches over all the items before it
(or after it) is quadratic even when every operation in it is linear.

Three ways the formatter did it, and what replaced each:

- *Asking each item about all its later siblings.* Inserting a comment
  asked every child whether any later child started before the comment, a
  fold over the rest for every child. The answer is the same for all of
  them, the index of the last child that starts at or before the comment,
  so it is now computed once. 1,000 comments in a body went from 65.3 s to
  0.53 s.
- *Slicing off everything before an item and folding over it.* Pairing
  each item with the comments leading it took a slice and a fold over every
  earlier item, for each item. One pass in each direction now records, for
  every index, where its comment run ends and which comment leads it.
- *Searching from one end, every time.* Comments arrive in source order,
  so finding where each goes by searching from the end costs the items
  after it, and a list's comments are quadratic. The children are in
  source order, so a binary search finds the place in a logarithm. With the
  next fix it took 16,000 commented list items from 52.6 s to 18.4 s.

## 4. Recomputing a summary after every change

The formatter's tree caches, on every node, a summary of its subtree: its
first and last positions, its range of rows, whether it holds a comment.
Placing a comment rebuilt the node it landed in, and the rebuild
recomputed that summary over all the node's children. One node with many
comments is then quadratic, however fast each recomputation is.

The fix is to update the summary from what changed: the new range of rows
is the old one widened by the child that grew. It needs care, because the
update has to give exactly what the recomputation would. Check the
conditions under which the shortcut is exact (here, the removed child's
rows lie inside the added one's, and no bracket was added or removed), and
recompute when they do not hold.

Two things learned doing it:

- *Small cases do not need the shortcut, and pay for it.* On a node of two
  or three children, the tests and the record update cost more than
  recomputing. The formatter recomputes at 16 children or fewer; without
  that cutoff an operator chain, whose nodes have two children each, took
  60% longer.
- *Check that it gives the same answer.* Run the old and the new code side
  by side on the same inputs and compare. Doing that for the binary search
  above found one container whose children are *not* in source order (an
  `import`'s `as` and alias are placed after its `exposing` list), and it
  is now searched the old way.

## 5. As deep as the input is long

Recursion that goes one level deeper for each element of the input is
linear in time, but it is limited by the stack, and the stack differs by
target:

| target | how deep recursion can go |
|---|---|
| JavaScript, on node | about 1 MB of stack by default: a few thousand frames, fewer for large functions |
| native | the program runs on a thread with a 1 GiB stack |
| BEAM | the stack grows on the heap, until memory runs out |

On node, `geng fmt` failed with `RangeError: Maximum call stack size
exceeded` on an expression of 2,000 `+` operators. Two kinds of depth were
behind it.

*Data as deep as the input.* The parser stores `a + b + c` as
`(a + b) + c`, one level per operator, and the formatter's own tree kept
the chain nested the other way: each `op operand` step held the rest of the
chain. Every function that walked the tree recursed once per operator. The
tree now holds a chain flat: the first operand, then one `op operand` node
for each operator, side by side. A chain of 4,000 commented terms took
13.7 s on a raised stack and now takes 0.9 s on the default one; at 16,000
it ran out of memory and now takes 5.2 s.

When you design a type, ask how deep a value of it gets as the input
grows. A list of steps is better as an `Array` of steps than as a step
holding the next one.

*Recursion over data you cannot change.* Walking down a left-nested tree is
a loop if the recursive call is a *tail call*: the last thing the function
does, with nothing left to do after it returns. The compiler turns a
function's calls to itself in tail position into a loop on the JavaScript
and native targets, and the BEAM does the same.

Before: the recursive call is in the middle of building the result.

```geng
flattenBinop expr =
    when expr.value is
        Binops { left, operator, right } ->
            let
                rest =
                    flattenBinop left
            in
            { operands = Array.pushLast right rest.operands
            , ops = Array.pushLast operator rest.ops
            }

        _ ->
            { operands = [ expr ], ops = [] }
```

After: what was built so far is passed along, so the call is the last
thing.

```geng
flattenBinop expr =
    flattenBinopHelp expr (Builder.empty 0) (Builder.empty 0)


flattenBinopHelp expr rightOperands rightOps =
    when expr.value is
        Binops { left, operator, right } ->
            flattenBinopHelp left (Builder.pushLast right rightOperands) (Builder.pushLast operator rightOps)

        _ ->
            { operands = Array.pushFirst expr (Array.reverse (Builder.toArray rightOperands))
            , ops = Array.reverse (Builder.toArray rightOps)
            }
```

(It also fixes the first mistake: the old version pushed onto an array at
every level.)

A call is only a tail call if nothing waits for it. A call made inside a
function passed to `Result.andThen`, `Maybe.map` or a fold is not one: it
runs inside that function, and that function's frame waits. This is still
recursion:

```geng
-- Still recursion: compareLevels runs inside andThen's callback.
compareThis level
    |> Result.andThen (\{} -> compareLevels (level - 1))
```

It loops when the `Result` is matched directly, and the call is the
branch:

```geng
compareLevels level =
    when compareThis level is
        Err e ->
            Err e

        Ok {} ->
            compareLevels (level - 1)
```

*A value that grows with the depth.* The comparison also built a string at
every level, naming where it was (`"binop.left binop.left binop.left ..."`),
so each level's string was as long as the depth. It now writes the depth as
a number, `binop.left*3`. When a value like that is only needed to report
a failure, build it when the failure happens. The Geng compiler's Core
reader does this with the path to the field it is reading: it keeps the
path as a chain of `{ segment, parent }` and turns it into an array only to
report an error, which took 264 MB out of the compiler compiling itself.

## The same code on different targets

The targets do not even agree on which code is quadratic. Growing an
`Array` is the large case (section 1): a loop that pushes twice onto one
version and reads both, or drops the last element and pushes in the next
step, is quadratic natively and on JavaScript, where `Array` is a slice,
and linear on the BEAM, where a grown array is a persistent tree. Code
tested only on the BEAM can hide a quadratic on the other two.

Where all three are quadratic, they still pay differently, and not always
in the order you would guess. A loop of 64,000 pushes that copied at every
step took 0.5 s natively, 7.8 s on node and 13 s on the BEAM; node's time
was mostly the kernel, since V8 maps every array over 128 KB afresh and
each copy faults its pages in. The forked shapes of section 1 are
quadratic natively and on node, and at 80,000 take 1.6 s and 32 s. Measure
on the target you ship, at the sizes you expect.

## A checklist for review

- A fold whose accumulator is an `Array` that grows: `pushLast`,
  `pushFirst`, `++`. Natively and on JavaScript, check that each step
  extends one array once, and that nothing pops the last element to push it
  back outside the `when` shape the compiler rewrites; the BEAM is linear
  either way. A whole-array function or an `Array.Builder`, used once, is
  linear everywhere.
- A loop that inserts or removes one element at a time away from the ends:
  quadratic on every target.
- A `let` binding that does real work but is read by only some branches.
  Make it a function of `{}`.
- Inside a loop over items, a fold, search or slice over the items before
  or after the current one. Compute it once, in a pass of its own, or
  search a sorted array by bisection.
- A cached summary recomputed over a whole collection after each change.
  Update it from what changed, and fall back to recomputing when you cannot
  show the update is exact.
- A data structure that nests once per input element, or a recursion that
  does. Make the data flat, and make the recursion a tail call, and check
  that the call is really in tail position, not inside a callback.
- A string or array built at every level of a recursion, to describe where
  it is. Build it only on failure.

When you change code like this, compare its output with the old code's on
many inputs before you trust it. Every fix on this page was checked that
way, and one of them was wrong until it was.
