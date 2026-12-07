# Debug and optimized builds

`Debug` is for development: an optimized build and a package refuse it.

`Debug.log` prints a value as it passes through, and `Debug.todo` stands in
for code not written yet. Both are impure functions typed as pure ones. An
optimized build may move a pure call out of a loop, run it once instead of a
thousand times, or delete it when its answer is unused: in exactly the
places you would want a log, it would stop working. So `geng make --optimize`
refuses a program that uses `Debug`, and a package may not use it at all:
`geng package validate` and `bump` refuse a version that does, and a build
refuses a dependency reached by a version that does. A package taken from a
`[sources]` path may use it in a development build, so a library can be
debugged from an application; an optimized build refuses it there too.

Before an optimized build:

- Remove the `Debug.log` calls. To show a value in output that ships, use
  `inspect`, which turns any `Inspect` value into the same string on every
  target and is allowed everywhere.
- Write the branches `Debug.todo` stood in for. A branch that really cannot
  happen is usually a sign the types could say so: a custom type without
  that case, or a refinement (`geng help refinements`).

`Debug.log` takes an `Inspect` value, so a function, a `Task`, or an
abstract type whose author wrote no instance cannot be logged.
