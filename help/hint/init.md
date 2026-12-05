# Starting a project

`geng init` makes a `geng.toml` and a `src/` directory, which is all a Geng
project needs.

```
geng init
```

It asks before writing anything. `--platform=node` starts a program for
Node.js, `--platform=browser` (the default) one for the browser, and
`--package` a package instead of an application.

## `geng.toml`

The manifest says what the project is and what it depends on:

```
[application]
geng = "0.6.0 <= v < 0.7.0"
runtime = "node"
target = "js"

[dependencies]
"github.com/geng-language/node" = "6.1.3 <= v < 7.0.0"
```

- `runtime` is where the program runs: `browser`, `node`, `beam` or `os`.
- `target` is what it is built to: `js`, `beam`, `native` or `wasm`.
- `[dependencies]` lists packages by name with the versions you accept.
  `geng package install NAME` adds one; `geng.lock`, which `geng` writes, holds
  the versions chosen, and is committed with an application.
- `[sources]` takes a package from a path, for one you are working on beside
  your project.

## `src/`

Your modules go here, one file each, named as the module is: `Main` is
`src/Main.geng` and `Json.Pretty` is `src/Json/Pretty.geng`.

## Building

```
geng make Main
```

builds the module `Main` and what it imports. `geng run` builds and runs it.
`geng help language` shows what goes in the files.
