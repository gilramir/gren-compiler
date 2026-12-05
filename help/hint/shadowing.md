# Shadowing

Geng refuses a name defined twice where both are in scope, so a name always
means one thing.

```
f : Int -> Int
f x =
    let
        x =
            2
    in
    x
```

Inside the `let`, `x` could mean the argument or the new value. Other
languages pick the newer one, and linters warn about it, since reading the
code then depends on knowing which. Geng refuses it. Give one of them a more
helpful name:

```geng
f : Int -> Int
f x =
    let
        doubled =
            x * 2
    in
    doubled
```

The same holds for the arguments of a lambda, the variables of a pattern, and
the names in a `let`. A top-level definition of your module may share a name
with one imported unqualified; the one in your module is meant.
