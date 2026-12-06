# Testing

Tests are written with the `test` package and run with `geng test`, which
finds every module in the project that exposes `suites : Array Suite`,
builds them for the project's target and runs them.

```geng
module Strings exposing (suites)

import Expect
import Fuzz
import Task
import Test exposing (Suite)


suites : Array Suite
suites =
    [ Test.suite
        { name = "String"
        , setUpSuite = Test.noSuiteFixture
        , tearDownSuite = Test.noTearDown
        , setUp = Test.noFixture
        , tearDown = Test.noTearDown
        , tests =
            [ Test.group "reverse"
                [ Test.pure "has no effect on a palindrome" <| \_ ->
                    Expect.equal "hannah" (String.reverse "hannah")
                , Test.fuzz Fuzz.string "twice is the original" <| \s ->
                    Expect.equal s (String.reverse (String.reverse s))
                ]
            , Test.test "a task's answer" <| \_ ->
                Task.succeed "cba"
                    |> Task.map (Expect.equal (String.reverse "abc"))
            ]
        }
    ]
```

## Suites and tests

A suite has a name, its tests, and four fixtures. `setUpSuite` runs once
before the suite's tests and `tearDownSuite` once after them. `setUp` runs
before each test, given what `setUpSuite` answered, and makes the value the
test is given. `tearDown` runs after each test. A suite without fixtures
uses `Test.noSuiteFixture`, `Test.noFixture` and `Test.noTearDown`.

A test is one of three kinds:

- `Test.pure name body`: the body is an `Expectation`.
- `Test.test name body`: the body is a task that answers an `Expectation`.
  It fails if the task fails, and errs if it has not finished in 60
  seconds. `Test.testWith { deadline = ms }` sets another deadline.
- `Test.fuzz fuzzer name body`: a pure body tried with 100 generated
  inputs. When one fails, the test reports the smallest input that still
  fails. `fuzz2` and `fuzz3` take two or three fuzzers; `fuzzWith` sets the
  number of runs and a distribution.

`Test.group name tests` names an array of tests. A test's qualified name is
its suite's, its groups' and its own, joined with ` / `:
`String / reverse / has no effect on a palindrome`. A blank name, or two
tests with one qualified name, is an error of the suite's, which fails the
run and says which name.

A test that crashes, through `Debug.todo` or by running out of stack, is
reported as an error, and the run goes on.

## Running them

```
geng test
geng test "String / reverse"
geng test --list "Dict*"
geng test --seed 1224954760 --fuzz 1000
```

A pattern is matched against a test's qualified name and each name above it,
so `String` selects the whole suite and `String / reverse` the group. `*`
matches any characters and `?` one. With no pattern, every test runs.

Each run prints a line for each suite, each failure in full, and a summary:

```
Ran 3 tests in 7 ms, with fuzz seed 1224954760

OK — 3 passed
```

`geng test` exits 1 when a test failed or erred. Give the seed back with
`--seed` to run a failing fuzz test with the same inputs. Each fuzz test's
inputs come from the seed and its own name, so it gets the same inputs alone
as with the others.

The options:

- `--verbose`: a line for each test as well.
- `--list`: the qualified names of the selected tests, and nothing run.
- `--json`: one JSON event a line, as `go test -json` writes them.
- `--junit-xml PATH`: the results as JUnit XML too.
- `--fuzz N`: how many inputs each fuzz test tries.

## On each target

On node the tests run with `test-runner-node`, natively with
`test-runner-os`, and on the BEAM with `test-runner-beam`. On the BEAM each
test runs in a scope of its own, and a project whose manifest names a
supervisor is started as its application before the first test.

A program can run suites itself, without `geng test`, with its platform's
runner:

```geng
module Main exposing (main)

import Expect
import Node
import Task exposing (Task)
import Test
import Test.Runner.Node


main : Task Never {}
main =
    Node.getEnvironment
        |> Task.andThen
            (\env ->
                Test.Runner.Node.run env
                    [ Test.suite
                        { name = "arithmetic"
                        , setUpSuite = Test.noSuiteFixture
                        , tearDownSuite = Test.noTearDown
                        , setUp = Test.noFixture
                        , tearDown = Test.noTearDown
                        , tests = [ Test.pure "adds" <| \_ -> Expect.equal 4 (2 + 2) ]
                        }
                    ]
            )
```

It takes the same options and patterns as its arguments.
`Test.Runner.Node.runWith` is for suites that need a permission, such as
the file system's, or a set-up and tear-down around the whole run.
