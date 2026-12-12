# What the compiler proves: `geng report proofs`

`geng report proofs` says, function by function, what the compiler proved about
your program and where the program falls back to a default.

It is for anyone reviewing a Geng program, their own or one an LLM wrote.

```
geng report proofs Main
```

It builds `src/Main.geng` as `geng make` does, up to the refinement checker,
and builds nothing after it. It reports on your own code: the application,
and each package your `geng.toml` takes from a path inside the same
repository. `core`, a package fetched from a registry, and a path outside
your repository are libraries: the checker uses what they promise and does
not report on them.

## What it says

```
geng report proofs: fallbacks/app

  0 checks hold    2 fallbacks never run    4 can run    1 open

Main
  never runs   lastOf:17       the Nothing branch never runs
  can run      headOr:23       the default of Maybe.withDefault is used when Array.length a = 0
  never runs   firstWord:29    the default of Maybe.withDefault is never used
  can run      at:40           the _ branch runs when Array.length the array at 35:22 = 3, i = 3
  can run      parsed:51       the Err branch runs
  open         total:57        the sum a + b can wrap, when a = -2147483648, b = -1
  can run      total:62        the Nothing branch runs when Array.length the array at 57:28 = 3, a = 3, b = 0
```

Every line is one of four things:

- **checks hold**: in that function, refined conditions the compiler showed
  are met at calls, and sums it showed cannot wrap, counted. It says what
  was proved there, never that the function is correct.
- **never runs**: a *fallback* the compiler showed no values reach. A
  fallback is a `Nothing ->` or `Err _ ->` branch, a `_ ->` (or a name)
  after `Just` or `Ok`, or the default of `Maybe.withDefault`,
  `Maybe.withDefaultLazy` or `Result.withDefault`.
- **can run**: a fallback that values reach, with values that do, when the
  compiler has them. This is the list to read: for each, ask whether the
  program can be in that state, and whether the default is the right
  answer when it is.
- **open**: a check the compiler could not prove: a sum that can wrap, with
  the values that make it wrap, or a question it could not decide. A sum
  is asked about only where it feeds a check, as in `total`, where `a + b`
  is the index of a read, or where it cost a loop what the compiler would
  otherwise have known (below).

### A sum that cost a loop a fact

The compiler works out for itself what stays true from one turn of a loop
to the next, such as `0 <= i` for a counter that starts at 0 and only goes
up. It keeps such a fact only if no sum the loop relies on to show it can
wrap. When one can, the fact is not known, and `geng report proofs` says where,
why and what was lost:

```
  open         walk:15          the sum i + 2 can wrap, when Array.length a = 2147483647, i = 2147483646, so walk's invariant 0 <= i is not inferred
```

Nothing you wrote asked about `i + 2`, so the build takes the program. The
line is there because the sum really can wrap, and because the loop would
know more if it could not. In that example, stopping two before the end
(`i < Array.length a - 1`) fixes both: the sum cannot wrap, and the loop
knows `0 <= i && i <= Array.length a`.

A product is asked the same way, and its factors' bounds settle it as they
settle any product: `clamp 0 10000 by * f.w`, with `f.w` at most 1,250 by
its record's rule, cannot wrap, and the loop keeps what it reads. One
factor with no upper bound leaves the line open. Where a bound is real but
the compiler does not see it, as a counter's known only inside another
loop, write it: a `clamp`, a test, or a refinement on the loop's arguments.

A rule on a record type (see `geng help refinements`, "A refined record
alias is a type of its own") is checked each time a record of that type is
built or updated. Those checks are counted on a line of their own, since
one rule on a record updated in fifty places is fifty checks of one fact.

A fallback that can run is not a bug. `parsed`'s `Err` branch runs when the
string is not a number, which is what it is for. The report shows you where
the program depends on a default, so you can look at each one in seconds
instead of finding them by reading every line.

## Moving a fallback into a proof

Most fallbacks that can run in a program that reads input are meant to. For
the others, the fix is usually to tell the compiler what you know:

- an index that is always in range: refine the parameter or the record that
  holds it, and read with `Array.getProven`; the fallback is gone;
- two arrays read at the same index: walk them together with `Array.map2`;
- a `withDefault` on a lookup that cannot fail: a rule on the type that
  says why.

Then run the report again. The fallback is gone, not just marked "never
runs", and the checks that hold have grown: the build itself now proves
what the fallback was guarding.

## A fallback you mean: `meant`

When a fallback runs by design, say so where it is, with why:

```geng
type Reason
    = {-| what tmux, a file or the network sent was short or missing -}
      Input
    | {-| a setting not in the file, which has its default -}
      Unset


firstWord words =
    when Array.first words is
        Just w ->
            w

        Nothing ->
            meant Input ""


width set =
    Maybe.withDefault (meant Unset 80) set
```

`meant Reason expression` is the expression's value; the program runs as if
it were not there. Its reason is a constructor of a type of your own with
no arguments, whatever you name them, and it must say why: a doc comment on
its variant (`{-| ... -}` before its name, on the line above or after the
`=` or `|`), which the report shows beside every `meant` that names it. A
reason without one is refused by the build, `REASON WITHOUT WORDS`; a
reason you cannot say in a line is likely two.

`meant` is allowed only as the whole value of a fallback (a `Nothing` or
`Err` branch, a `_` after `Just` or `Ok`) or the whole default of
`Maybe.withDefault`, `Maybe.withDefaultLazy` (the function's body) or
`Result.withDefault`. Anywhere else the build refuses it, `MEANT IS NOT A
FALLBACK`.

The report shows a marked fallback that can run as `meant`, with its
reason, and keeps it off the `--baseline` list. A mark is a claim the
compiler tests, and never turns a check off:

- a marked fallback the compiler shows never runs is `STALE`;
- a constructor of a reason type that no `meant` uses is `UNUSED`;

and either one fails `geng report proofs`, with or without a baseline, every time.
Nothing records them to pass: take out the stale `meant` (and the fallback,
if nothing reaches it), or the reason nobody uses.

```
  meant        firstWord:29     the Nothing branch runs when Array.length words = 0, meant: Main.Input (what came from outside was missing)
  STALE        firstOfThree:46  the Nothing branch never runs, but is marked meant Main.Input (what came from outside was missing)
  UNUSED       Reason:29        the reason Main.Closed (nothing uses this one) is used by no meant
```

A marked fallback the compiler cannot decide stays `open`, marked or not,
and everything else in the branch is checked as before.

## Its other outputs

- `--json FILE` writes the report as data: the totals, and each module's
  goals with what was asked, the outcome and the values.
- `--html DIR` writes `DIR/index.html`, one page with no other files: the
  totals, the fallbacks that can run with the source around each, grouped
  as index reads, other library lookups and your own functions, the open
  checks, and each module's source with every check marked on its line.
- `--baseline FILE` holds the program to a list: every fallback that can
  run and every open check, by module, function and what was asked,
  without line numbers. A run that finds one not on the list prints `NEW`
  for each and fails; one gone is printed as `gone` and passes. A file that
  is not there is written. `--update` writes it again from this run.

`--baseline` is for CI. The change it catches is the one a reviewer misses:
a new `Maybe.withDefault 0` where the code used to prove the value was
there.

```
NEW   1  Main  parsed  the Err branch reachable
5 entries against ../baseline.tsv: 1 new, 0 gone.
-- NEW FALLBACKS OR OPEN CHECKS ------------------------------------------------
```

## What it costs

It builds the program up to the checker and has the checker go through
every function of your own code, where a build checks only the functions
that owe something. On a terminal emulator of about 30,000 lines of its
own, it takes 23 seconds.
