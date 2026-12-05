# Infinite types

An infinite type comes from a value used as if it were two types at once,
one inside the other; it is nearly always a mistake in the code, not in the
types.

```
f x =
    x x
```

Here `x` is called with itself as its argument, so its type would be a
function whose argument is its own type, which never ends.

Usual causes:

- **Arguments in the wrong order or missing.** `Array.foldl step acc xs`
  with `step`'s arguments swapped, or a function given to itself.
- **A name used for two things.** The same variable treated as an element in
  one place and as the array in another.
- **A recursive call with the wrong arguments.** A function that passes
  itself, or its own result, where it meant an element.

Write a type annotation for the function and its helpers. With the
annotation, the error points at the place where the code disagrees with what
you meant, which is usually much easier to read than the inferred type.
