# Custom types

A `when` expression handles one type of value; to handle values of several
kinds, make a custom type with a constructor for each.

Each branch of a `when` must match the same type, so this is refused:

```
when value is
    True ->
        "yes"

    1 ->
        "one"
```

When a value can be one of several kinds, say so with a type:

```geng
type Answer
    = Flag Bool
    | Count Int
    | Word String


describe : Answer -> String
describe answer =
    when answer is
        Flag True ->
            "yes"

        Flag False ->
            "no"

        Count n ->
            String.fromInt n

        Word w ->
            w
```

The compiler checks that a `when` has a branch for every constructor
(`geng help hint missing-patterns`), so adding a constructor later shows you
every place that has to handle it.

A type whose constructors are exposed (`exposing (Answer(..))`) is
transparent: a reader sees its structure, and it is compared and ordered by
that structure. A type exposed without its constructors is abstract; it says
how it compares in its documentation (`geng help hint docs`).
