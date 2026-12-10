# Simulation

`geng simulate` runs a program's tasks on a simulated clock, file system and
child processes, through every order their events can complete in, and
replays any failure it finds exactly.

Everything that happens at once happens in an order the run chooses. The
search tries the orders a few departures from the first at a time, then at
random, and a failure is printed with the choices that made it.

## A first simulation

Two tasks each read a count from a file, add one, and write it back. Run at
once, they can both read before either writes:

```geng
module Main exposing (main)

import Bytes
import FileSystem
import FileSystem.Path as Path exposing (Path)
import Simulation
import Task exposing (Task)


counter : Path
counter =
    Path.fromPosixString "count.txt"


{-| Read the count, add one, and write it back. -}
bump : FileSystem.Permission -> Task FileSystem.Error {}
bump fs =
    FileSystem.readFile fs counter
        |> Task.map (\bytes -> Bytes.toString bytes |> Maybe.andThen String.toInt |> Maybe.withDefault 0)
        |> Task.andThen (\n -> FileSystem.writeFile fs (Bytes.fromString (String.fromInt (n + 1))) counter)
        |> Task.map (\_ -> {})


{-| Two bumps at once, from a count of zero. -}
twoBumps : FileSystem.Permission -> Task String {}
twoBumps fs =
    FileSystem.writeFile fs (Bytes.fromString "0") counter
        |> Task.andThen (\_ -> Task.concurrent [ bump fs, bump fs ])
        |> Task.andThen (\_ -> FileSystem.readFile fs counter)
        |> Task.mapError FileSystem.errorToString
        |> Task.andThen
            (\bytes ->
                when Bytes.toString bytes is
                    Just "2" ->
                        Task.succeed {}

                    other ->
                        Task.fail ("the count is " ++ Maybe.withDefault "not text" other ++ ", not 2")
            )


main : Task Never {}
main =
    FileSystem.initialize
        |> Task.andThen
            (\fs ->
                Simulation.run
                    [ Simulation.task "two bumps count two" (twoBumps fs) ]
            )
```

The project depends on `github.com/geng-language/simulation`. A simulation
is a named task: it passes when the task succeeds, and fails when the task
fails, crashes, or stalls with nothing left to happen. `main` hands them to
`Simulation.run`.

```
geng simulate Main
```

```text
-- SIMULATION FAILED: two bumps count two

Found by the search, 0 departures from the first choice (run 1), and the task failed: the count is 1, not 2

Its events, in order:
         0 ms  FileSystem.writeFile "count.txt"
         0 ms  FileSystem.readFile "count.txt"  (one of 2 due)
         0 ms  FileSystem.readFile "count.txt"  (one of 2 due)
         0 ms  FileSystem.writeFile "count.txt"  (one of 2 due)
         0 ms  FileSystem.writeFile "count.txt"
         0 ms  FileSystem.readFile "count.txt"

Its choices are 0.0.0. To run it again:

  geng simulate Main --name="two bumps count two" --replay=0.0.0
```

Each event is an effect completing, at its virtual time. "One of 2 due"
marks a choice: two events were due at once, and the run took one. Run with
`Task.sequence` in place of `Task.concurrent`, the bumps cannot interleave,
and it says `two bumps count two: passed, every path: 1 run`.

## How it searches

`geng simulate` builds the module as `geng make --simulate` does: each effect
is its package's simulation, from `src/Ext/Sim/`, on the virtual clock. Then
each simulation runs many times, each run from the start:

1. Every run whose choices depart from the first option at most once, then
   at most twice, and so on. The first failure found this way departs the
   fewest times, so it is the shortest to read. A simulation whose every
   run is covered says `passed, every path`.
2. Then seeds 1, 2, 3 and up, each choosing at random, for the rest of its
   time.

The flags:

- `--budget=SECONDS`: the time to spend, shared among the simulations; 10
  without it.
- `--late=MS`: how many milliseconds late a timer may fire, each lateness a
  choice; 2 without it, since exact timers hide races.
- `--name=NAME`: only this simulation.
- `--replay=CHOICES`: one run, with these choices, printed whole.

The command exits 1 when a simulation fails.

## What is simulated

- **Time.** `Process.sleep`, timers, `Time.now`, and the order of tasks
  that are ready at once.
- **Entropy and the console.** `Random` is seeded by the run, and what is
  written goes to the report.
- **Files.** `FileSystem` is a file system in memory, which starts with
  `/home/simulation`, the working directory `/home/simulation/work` and
  `/tmp`, all empty. Operations complete as events, so two tasks on one
  file interleave as they could on a disk, and their failures carry node's
  codes and messages. A directory lists its entries in one order or
  another, a choice, as real file systems differ.
- **Streams**, a child's included, and the process's environment, a fixed
  one.
- **Child processes**, through stand-ins (below).

A build that reaches an effect with no simulation is refused, naming the
`src/Ext/Sim/` file it needs. HTTP, file watching and file ownership are
not simulated, and only JavaScript is: a `beam` or `native` project is
refused. A package with externs of its own gives each a simulation in
`src/Ext/Sim/<Module>.js`.

## Stand-ins for programs

A simulation starts no real program. `ChildProcess` runs a stand-in that the
simulation gives, and a program with none fails to start, as one that is
not installed does:

```geng
module StandIns exposing (compiler)

import Bytes
import Simulation


{-| `cc`, which fails on `bad.c` and compiles anything else in 40 ms. -}
compiler : Simulation.Program
compiler =
    Simulation.program "cc"
        (\arguments ->
            if Array.member "bad.c" arguments then
                { exitCode = 1, output = Bytes.empty, errors = Bytes.fromString "bad.c:3: error\n", milliseconds = 40 }

            else
                { exitCode = 0, output = Bytes.empty, errors = Bytes.empty, milliseconds = 40 }
        )
```

`Simulation.withPrograms [ compiler ]` gives it to a simulation. How long a
stand-in takes is virtual time, so the order in which programs end is one of
the choices. There are four kinds:

- `program`: from the arguments to how it ends.
- `programWithInput`: the same, given all that was written to its input.
- `programTask`: a task, which does what the program would to the simulated
  world, as `git clone` writes a checkout.
- `programTalking`: a task given the child's streams and environment, which
  reads what the program writes to it as it writes it, for a program that
  answers one line and waits for the next.

## Faults

```geng
module Faults exposing (simulation)

import Simulation
import Task


simulation : Simulation.Simulation
simulation =
    Simulation.task "a save that fails keeps the last one" (Task.succeed {})
        |> Simulation.withFaults 1
```

`withFaults n` lets a run have up to `n` faults. While one is left, each
operation that can fail is a choice, and the search tries the runs with the
fewest faults first. A fault does what the real failure does: a read answers
`EIO`, a write `ENOSPC`, an open `EMFILE`, a child does not start, and a
`writeFile` that fails has already emptied the file, as node's does. Check
what must hold whatever the disk does, as a save that fails keeps the last
one whole. `Simulation.noMoreFaults` ends the faults part way, so a task can
check that what a fault broke does not break what comes after.

## Files and the environment

- `Simulation.withFiles host simulated` starts the simulated file system
  with a host directory's files, read once and copied for each run: a real
  project as a simulation's input.
- `Simulation.hostFiles directory` reads a host directory outside the
  simulated world, where no fault reaches: a stand-in's own data.
- `Simulation.withEnvironment` adds variables to the simulated process's
  environment, which a child inherits.

## Run for real

Built without `--simulate`, as `geng run` builds it, `Simulation.run` runs
each simulation once against the real world and says whether it passed. The
search, faults, stand-ins and seeded files are the simulation's alone.
