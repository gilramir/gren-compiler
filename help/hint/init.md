# Starting a project

`geng init` makes a `geng.toml` and a `src/` directory, which is all a Geng
project needs.

```
geng init
```

It asks before writing anything. `--platform=node` starts a program for
Node.js, `--platform=browser` (the default) one for the browser, and
`--package` a package instead of an application. A `src/` already there is
kept, with what is in it.

## `geng.toml`

The manifest says what the project is and what it depends on:

```
[application]
geng = "0.6.0 <= v"
runtime = "node"
source-directories = ["src"]

[dependencies]
```

- `runtime` is where the program runs: `browser`, `node`, `beam` or `os`.
- `target` is what it is built to: `js`, `beam`, `native` or `wasm`; without
  it, `js`.
- `[dependencies]` lists packages by name with the versions you accept. The
  standard packages, `node` and `browser` among them, come with `geng` and are
  never listed.
  `geng package install NAME` adds one; `geng.lock`, which `geng` writes, holds
  the versions chosen, and is committed with an application.
- `[sources]` takes a package from a path, for one you are working on beside
  your project.
- `source-directories` lists the directories, relative to `geng.toml`, that
  an application's modules are found in; without it, `["src"]`. A second one
  lets a project share modules with another, as a test project for an
  application's pure modules does with `["src", "../../src"]`. A package's
  modules are always in `src/`.

## `src/`

Your modules go here, one file each, named as the module is: `Main` is
`src/Main.geng` and `Json.Pretty` is `src/Json/Pretty.geng`.
A link, to a file or a directory, is followed as if what it points at
stood there; one that leads nowhere or loops back is an error that names it.

## Building

```
geng make Main
```

builds the module `Main` and what it imports. `geng run Main` builds and runs
it, and `geng run Main -- a b` passes it the arguments after `--`, each as
written. `geng help language` shows what goes in the files.
