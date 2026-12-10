# Geng

The compiler for Geng, a pure functional programming language that builds to
JavaScript, the BEAM, native code and WebAssembly. Geng began as a fork of
[Gren](https://gren-lang.org), which began as a fork of Elm. The language,
its guides and how to install it are at [geng-lang.org](https://geng-lang.org).

## Build from source

This project uses [devbox](https://www.jetify.com/devbox) for managing
dependencies required to build the project. If you don't want to use devbox,
you can find a list of the required dependencies and the commands for
building the compiler in `devbox.json`.

The compiler is in two parts. The part written in Geng lives in `src`, and
once built it acts as a front end to the part written in Haskell, which lives
in `compiler`, `builder` and `terminal`.

To build the compiler:

1. Use `devbox run prepare-deps` to set up the required dependencies. The
   first time you run this it might take a while.
2. Build the compiler with `devbox run build`. This creates an `app` file and
   a `geng` executable in the project root directory.

You can now run the compiler with `node ./app` or just `./app`. This either
requires `node` to be installed, or that you've entered the development shell
with `devbox shell`. To run it with the Haskell part you've just built, set
the path to that binary in a `GENG_BIN` environment variable, like:
`GENG_BIN=$PWD/geng node ./app`.

You might also want to study the scripts defined in `devbox.json`. You can
execute one of these scripts by running `devbox run <script_name>`.
