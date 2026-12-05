# Bad recursion

A value defined in terms of itself, with nothing in between, never finishes
being defined.

```
x : Int
x =
    x + 1
```

To know `x` you need `x`, and so on forever, so the compiler refuses it.

## Mutation

Geng has no mutation: `x = x + 1` does not change `x`, it defines it again in
terms of itself. Give the new value a new name:

```geng
next : Int -> Int
next x =
    let
        y =
            x + 1
    in
    y * 2
```

## A typo

Often the right-hand side meant another name, one letter off. Check the names
the error points at.

## A recursive value you do want

A JSON decoder for a recursive type has to refer to itself. A function is
allowed to call itself, so delay the reference with `Json.Decode.lazy`:

```geng
import Json.Decode as Decode exposing (Decoder)


type Comment
    = Comment
        { message : String
        , responses : Array Comment
        }


decoder : Decoder Comment
decoder =
    Decode.map2 (\m r -> Comment { message = m, responses = r })
        (Decode.field "message" Decode.string)
        (Decode.field "responses" (Decode.array (Decode.lazy (\_ -> decoder))))
```

`lazy` takes a function, and the function's body is not run until the
decoder runs, by which time `decoder` is defined.
