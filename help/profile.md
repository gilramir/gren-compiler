# Profiling a native program

`geng profile` tells you where a native program's instructions go, and
which lines of your program they come from.

It splits them into your program's own code, checks the language makes for
you, and the work of building things in memory or collecting them.

```
geng profile Main -- input.txt
```

It builds `src/Main.geng` the way `geng make` does for the native target,
at `-O2` and with `--debug-info`, runs it under valgrind's callgrind with
what comes after `--`, and prints a report. The program's own output comes
first, as it would from `geng run`. Under callgrind a program runs about 45
times slower than on its own.

It needs valgrind and addr2line (binutils). If they are not on your `PATH`,
`GENG_VALGRIND` and `GENG_ADDR2LINE` name the ones to run.

## What it says

Its first line is the program run natively, outside callgrind, five times
under `perf stat`: the median of its instructions and of its cycles, and
the instructions a cycle. The rest of the report charges instructions,
which callgrind counts the same every run. The cycles are the time, and
two builds can move the two apart (a SIMD step reads 16 bytes in an
instruction or two). `GENG_PERF` names a `perf` other than the one on the
path; without one the line says so, and the rest is the same.

```
PROFILE: 741.5 instructions an operation, of 2000000

By kind:
  program          413.5   55.8%
  library           56.3    7.6%
  ownership         79.6   10.7%
  barrier            4.3    0.6%
  alloc             11.2    1.5%
  collect           73.6    9.9%
  prim              78.5   10.6%
  runtime            1.0    0.1%
  memory            23.5    3.2%
```

That is a terminal emulator's core scrolling a line, run with
`--ops 2000000` since its input was two million lines, so every figure is
per line. Without `--ops` the figures are millions of instructions in all.

| kind        | what it is |
|-------------|------------|
| `program`   | your program's own code |
| `library`   | a package's Geng code inlined into yours: `core`'s bounds checks are most of it |
| `ownership` | the test a write to a `Builder` makes that the builder owns its buffer (`geng help ownership`) |
| `barrier`   | what a write of a pointer into an older object tells the collector |
| `alloc`     | making objects |
| `collect`   | the collector |
| `prim`      | a primitive's own load or store |
| `runtime`   | the rest of the runtime |
| `memory`    | the C library: `memcpy`, `memmove`, `memset`, and start-up |

Then the costliest functions, each split the same way, and the costliest
lines of your program with their source:

```
By line of the program (50.3% of the instructions are on one; ...):
        36.0  Hot.geng:375  { s | rows = Builder.update p (Builder.fill 0 ext blank) s.r
              program 29.0, library 7.0
        35.0  Hot.geng:239  Maybe.withDefault 0 (Builder.get (phys s y) s.extent)
              program 35.0
```

A line's cost is all its runs together. With `--ops`, a line run three
times an operation shows three runs' worth. Under each line the report says
how many of its instructions ran how many times:

```
         9.0  Hot.geng:810  if b >= 0x20 && b < 0x7F then
              program 9.0
              runs, instructions × times an operation: 3 × 3.0
        12.0  Hot.geng:816  else if b == 0x1B then
              program 12.0
              runs, instructions × times an operation: 6 × 2.0
```

The test for printable ASCII is three instructions, run for each of a
line's three bytes; the bytes that fail it, `\r` and `\n`, go on through
the `else if`s, six instructions each. A line whose instructions ran
different numbers of times holds pieces of code that run apart, such as a
function inlined into it, or a loop and what comes before it. An
instruction that ran less than once in 10,000 operations is counted as
"rarely". The JSON has them as `runs`.

Not every instruction has a line. The C compiler's debug information names
no line for some instructions it moved or merged, and for code the compiler
made that you did not write. Those are still in the totals by kind and
under their function, which covers nearly all of a run (96.8% of the one
above); the line table covers what it can, and the report says how much.

### Why a call is a call

The compiler copies a small function into the line that calls it, and
leaves a larger one a call. Under a costly line the report says which calls
on it were left calls, and why:

```
        35.0  Hot.geng:239  Maybe.withDefault 0 (Builder.get (phys s y) s.extent)
              program 35.0
              Hot.phys is a call: its body is 31 nodes, and the limit is 24
```

A function over the limit, a recursive one, or one whose body holds a
lambda is not copied; a smaller `phys`, or its work written where it is
used, would be. Under the line too, when the compiler copied a record you
update where it could have written it in place, it gives the reason,
prefixed "in place, no:" (`geng help ownership`). Any `--debug-info` build
keeps both accounts beside its C, as `inline.tsv` and `inplace.tsv`.

A call your program makes into the runtime out of line, an allocation that
went to the collector for instance, is listed under the line that made it,
with everything it cost.

## The page

`--html profile.html` writes the report as one page you open in a browser,
with nothing outside it and no script: the kinds as a bar, the costliest
lines, each a link to its place, and each file of your program with its
lines' costs in the margin, shaded by cost. A line's kinds are in its
tooltip. `--json profile.json` writes the same figures for a program to
read. `--top 40` lists more of each table.

## Reading it

- Checks are a cost you can see. Above, ownership checks and `core`'s
  bounds checks are 18% of the line. A `Builder.get` whose index you know
  is in range still tests it; an index the compiler can prove in range
  needs no test (`Array.getProven`, `geng help refinements`).
- A function call is not always a call. Most of `core`'s small functions
  are copied into the line that calls them, so their cost is that line's,
  as `library`.
- Instructions are not time. A profile counts instructions, and two
  versions of a program can run the same number at different speeds: where
  the code lands in memory alone moved one program's hottest loop by up to
  30%. Time a change as well as profiling it.

## What two builds decided differently

When a change makes a program slower and the profile shows only where the
time went (`memmove`, say), `geng report decisions` says what the compiler did
differently:

```
geng report decisions before.native-build after.native-build
```

Each is the directory a native build with `--debug-info` keeps beside the
program (`geng profile` keeps one too); copy the first aside before
building the second. It lists the functions whose updates went from in
place to a copy, and why, and first the results that are no longer fresh,
since that is where a copy starts: one function whose result stops being
its own can make every caller's update a copy. Then the callees the
compiler now leaves calls in more places, with why ("its body is 30 nodes,
and the limit is 24"). A terminal emulator's scrolling, 117% slower after
an edit to its resize, came down to one line of this: `resizeTo`'s result
was not fresh.

## A build trained on the program's work

`geng profile` says where the time goes in the program as written. A
profile-guided build changes how the C compiler lays the program out:
clang is told which branches are taken and which calls are hot, from runs
of the program itself.

```
geng make Main --output=app --profile-generate   # a program that counts
./app typical-input-1                            # each run adds its counts
./app typical-input-2                            #   to app.profile/
geng make Main --output=app --profile-use=app.profile
```

The first build is slower to run and writes into `app.profile/` beside it,
which each `--profile-generate` build empties. `--profile-use` takes that
directory, one `.profraw` file, or a `.profdata` file already merged by
`llvm-profdata`. It needs clang (not gcc), and `llvm-profdata` of the same
version on `PATH` or named by `GENG_LLVM_PROFDATA`.

Train on all the work that matters. Code the runs never reached is laid out
as rarely run. On a terminal emulator trained on all thirteen of its
benchmark inputs, every input took 7% to 32% fewer cycles; trained on six,
two of the inputs left out took up to 11% more.

The counts can come from another program that runs the same code: a
terminal emulator can train its core in its benchmark, and build the
terminal with that profile. Clang matches functions by name and shape, and
says in one line how many no longer match, as after an edit; those are
compiled as without a profile. Train again after changing the code the
profile covers.
