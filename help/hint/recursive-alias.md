# Recursive type aliases

A type alias is another name for a type, so an alias that names itself
would be an infinitely large type; make it a custom type instead.

```
type alias Comment =
    { message : String
    , responses : Array Comment
    }
```

Expanding `Comment` gives a record holding an array of `Comment`, which
expands again, without end. A custom type stops the expansion, because its
name is a type of its own and not an abbreviation. You build one with
`Comment { message = "hi", responses = [] }` and take it apart with a `when`
or a function:

```geng
type Comment
    = Comment
        { message : String
        , responses : Array Comment
        }


message : Comment -> String
message (Comment c) =
    c.message
```

## Doing better

The suggested fix wraps the whole record. Often only part of it needs to
recurse, and a smaller type reads better. For a tree of comments, the
recursion is in the responses:

```geng
type alias Comment =
    { message : String
    , responses : Responses
    }


type Responses
    = Responses (Array Comment)
```

Now `Comment` stays a plain record, and only `Responses` needs unwrapping.

Two aliases that name each other are the same problem, and the same fix
applies to one of them.
