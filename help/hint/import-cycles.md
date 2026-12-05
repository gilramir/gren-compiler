# Import cycles

Modules may not import each other in a circle, directly or through others;
the compiler shows the cycle it found.

```
module A exposing (a)

import B
```

```
module B exposing (b)

import A
```

A module is compiled after the ones it imports, so a cycle has no first one.
It is also usually a sign that two modules are one design split in a place
where they cannot be separated.

## Breaking a cycle

- **Move the shared part out.** Often both modules need a type or a few
  functions. Put those in a third module that both import, and that imports
  neither.
- **Merge them.** If the two cannot be told apart, they are one module.
- **Pass a function in.** When `A` needs to call something of `B`, and `B`
  imports `A`, make the `A` function take what it needs from `B` as an
  argument, and let `B` pass it.

A common shape is a `Types` module holding the records and custom types that
several modules share, with each of the others importing it.
