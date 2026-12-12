# Running Geng natively

A program built for `target = "native"` is a Linux executable, or a
Windows one built on Linux, and this page says what it needs, what it costs
and how it differs from the others.

A native program is built by a C compiler from the C that Geng writes. It
means what the same program means on JavaScript and on
the BEAM, and prints the same output. What differs is what it costs, how it
fails, and what it needs from the machine.

The short version:

1. You need a C compiler, clang by default, and Linux on x86-64.
2. An executable runs on the machine that built it, or, built with
   `--platform=windows` by a mingw-w64 compiler, on Windows 10 and 11
   (below).
3. A program has a 1 GiB stack, and out of stack or out of memory it ends
   with exit status 1 and a message, as a crash does.
4. The collector is conservative: a value can live longer than it should,
   never shorter.
5. One thread runs every task. `Task.parallel` is `Task.concurrent`
   natively.
6. `stream`, `crypto` and `node` have no native implementation, so a
   program that imports one does not build.
7. Native is faster than node on most workloads. Where it is not, the
   reasons are below.

## What a build needs

*A C compiler.* `geng make` writes C and runs the compiler on `PATH` as
`clang`, or the one `GENG_CC` names. Without one it says so:

```
The C compiler is not part of this compiler. Put clang on your PATH, or tell
me which compiler to run with the GENG_CC environment variable.
```

clang 21 is the default. The test gates run every program with gcc too,
the machine's own: gcc 13.3 on Ubuntu 24.04 when this was written. Other
versions are not tested; gcc 11.5 has been seen to build and run a program.
A package's C++ is compiled by `clang++`, or the compiler `GENG_CXX` names,
and then the program is linked by it (see *C++* below).
Every build passes `-ffp-contract=off -fno-fast-math
-fstack-clash-protection` whatever else is asked, since the math
functions' bit-for-bit results depend on them, and the target is x86-64's
SSE. `GENG_CFLAGS` adds flags after the optimization level, so an `-O` in
it is the one the compiler takes.

*Optimization.* `geng make` compiles at `-O2`, `geng run` and `geng test`
at `-O0`, since their build is scratch and run once. `--optimize` changes
what Geng emits, not the C compiler's level.

*Build time.* Every build compiles the collector, Boehm, from the source
the compiler carries, so the machine needs no Boehm of its own. That is
about 1.4 s of every `-O2` build; a one-line program takes about 4.4 s to
build. The compiled collector is not cached yet.

*Linux, x86-64.* A build runs on Linux, for Linux or for Windows; nothing
else is supported: `darwin` is a platform name with no runtime behind it,
and a library's stack switch is written for x86-64 alone. The `os` package starts and waits for children
through pidfds, so it needs Linux 5.4 or later.

## Building for Windows

A Windows program is built on Linux, by a cross-compiler; Geng does not yet
run on Windows itself.

```
geng make Main --platform=windows --output=app.exe
```

*The compiler.* A build for Windows runs `x86_64-w64-mingw32-clang`, or
the compiler `GENG_CC` names, and its link needs a mingw-w64 runtime for
the UCRT. With nix, the geng repository's `scripts/windows-toolchain.sh`
builds nixpkgs' (`pkgsCross.ucrt64`) and prints the line that puts it on
`PATH`:

```
eval "$(scripts/windows-toolchain.sh)"
```

Without the compiler, the build says so and names it. With mingw gcc
instead of clang (`GENG_CC=x86_64-w64-mingw32-gcc`), every link asks for
`-lmcfgthread`, and `GENG_LDFLAGS` must give its directory
(`-L<mcfgthreads>/lib`); clang's link does not.

*What it makes.* One `.exe` (`app.exe` when `--output` names nothing),
linked statically: it imports only Windows' own DLLs and the UCRT's, which
every Windows 10 and 11 machine has, so nothing is shipped beside it. Every
program carries a manifest that makes it long-path aware, gives it UTF-8 as
its ANSI code page, for a C library that takes narrow strings, and runs it
with its caller's rights, so a program named "setup" or "update" is not
taken for an installer.

*`--platform`.* `linux` or `windows`; without it, the machine's. One
`geng.lock` serves both. A package declares the platform it is for with
`runtime = "linux"` or `runtime = "windows"` in its `[platform]`, and a
build for the other refuses it by name; a package for `os` keeps its C for
one platform in `src/Ext/linux/` or `src/Ext/windows/`, and the build
compiles the one directory it is for.

*System libraries and a window.* A package names the Windows libraries its
C calls, and an application with a window is linked for the GUI subsystem,
both in `[native]` (below: `libraries = ["user32"]`, `subsystem = "gui"`).

*Testing it on Linux.* Wine runs a Windows program on Linux, and
`geng test --platform=windows` is not there yet, so a test is a program
run under it: `wine app.exe`. Wine answers for the C library, files,
processes and the console's bytes. It does not answer for how a window or
a dialog looks, a console's fonts, a real Windows file system's case and
locking rules, or antivirus scanning a new `.exe`: those need a Windows
machine.

## What a build makes

A program with a `main` is an executable. `hello` is 313 KB, and starts in
4.6 MB resident.

*It is tied to the machine that built it.* With the toolchain `devbox`
provides, the executable's loader and C library are the ones in the build
machine's Nix store:

```
app: ELF 64-bit LSB pie executable, x86-64, dynamically linked,
     interpreter /nix/store/...-glibc-2.42-84/lib/ld-linux-x86-64.so.2
```

It runs outside `devbox` on that machine; running it elsewhere has not
been tried. Built with the system's own compiler instead
(`GENG_CC=/usr/bin/gcc`, gcc 13 on Ubuntu, for example), it uses the
system's loader and links only its libc and libm, as a library for other
programs must (below).

*Address space.* The program thread's 1 GiB stack and the young
generation's 512 MiB are reserved at start, not used. A program run under
an address-space limit (`ulimit -v`) below about 1.6 GB does not start: it
says `could not start the program's thread` or
`the nursery: no reservation`, and exits 1. A memory limit (a cgroup's)
does not count reservations.

*Debugging.* `--debug-info` compiles with `-g` and keeps the C, and every
build carries `#line`s from the Geng source, so gdb, perf and gcov report
Geng files and rows. The kept directory has `compile.sh` in it, the C
compiler's command as the build ran it:
`sh compile.sh [OUTPUT [FLAG...]]` compiles the directory's C again, into
OUTPUT or where the build put it, with any extra FLAGs after the build's
own, so a copy of the directory edited by hand compiles as the build did.
Beside it, `inline.tsv` is the compiler's account of the calls it did not
copy into their caller, and why, a line a call, and `inplace.tsv` its
account of each update of an affine record, written in place or why it
copies. `geng help profile` reads both.

## How a native program ends

| what happens | natively | on node |
|---|---|---|
| a crash, `Debug.todo` | exit 1, the message | exit 1, the message and a JavaScript stack |
| deep recursion | exit 1, `stack exhausted: ...` | exit 1, `RangeError: Maximum call stack size exceeded`, far sooner |
| out of memory | exit 1, `out of memory`, after one to ten `GC Warning:` lines | exit 134, V8's `FATAL ERROR ... heap out of memory` |
| a cgroup's memory limit | killed, 137, no message | the same |
| `main` waits for what nothing can deliver | exit 1, `main cannot complete: ...` | exit 1 |
| a write to a pipe nobody reads | ended by `SIGPIPE` | |

The full stack message is `stack exhausted: the program recursed deeper
than its 1 GiB stack`.

What was written before a crash is not lost with it: `Console` writes with
`write(2)` and no buffer. That costs a system call a write: 100,000 short
lines take 95 to 145 ms, where a buffer took 52 to 57 ms and node takes 191
to 249 ms. A program that writes many small pieces should build its text
and write it once.

*The stack.* A native program handles at least ten million frames of
non-tail recursion. Two things to know about it:

- A runaway recursion may never end. clang turns `1 + f (n + 1)`, with no
  base case reached, into a loop that touches no stack, so the program
  spins where node would end it. A recursion that does anything through the
  runtime after the call, allocate for instance, exhausts the stack and
  ends.
- `Bytes.Decode.guard` does not catch it. On JavaScript a decode that
  recurses too deep answers `Err "the stack was exhausted"`; natively the
  guard is the identity, so a decode deep enough to fill 1 GiB ends the
  program. That depth is far beyond node's.

*Boehm's warnings.* An executable lets Boehm write `GC Warning: ...` lines
to standard error, such as `Repeated allocation of very large block`, also
when it then does not run out of memory. A library silences them.

*Signals.* The runtime handles `SIGSEGV` and `SIGBUS`, for the stack's
guard, and nothing else: `SIGINT` and `SIGTERM` end the program at once,
and its `Task.bracket` release handlers do not run, unless the program
listens for them with `Os.Signal.listen`, which delivers them into a
`Source` instead. A C row that blocks a signal itself with
`pthread_sigmask` blocks it for the whole program, since the runtime's
other thread blocks every signal. A thread a C row starts should be started
with `geng_thread_start`, which blocks every signal in it, so that a signal
the program listens for is never handed to it.

## Memory

*The collector is conservative.* A minor collection copies young objects
into Boehm's heap, which never moves. Any word that looks like a pointer
keeps what it points at, so:

- a value can be kept after the program is done with it, if a stale word
  on the stack points at it, and with it everything it reaches, until that
  word is overwritten. This is a bounded leak, never a crash;
- there is no compaction, and the heap grows to about twice what is live;
- marking stops the program, on one thread, for about 4 ms for each 100,000
  small objects that are live, such as rows of a terminal's scrollback each
  a short `String`. A minor collection is a fraction of a millisecond. A
  string's or a `Bytes`' contents are never read as pointers, so binary
  data cannot keep anything alive by accident. A large structure of few
  objects (one `Bytes` per page of rows rather than one per row) is nearly
  free to mark.

`GENG_GC_PAUSES=<file>` makes a program write every collection it ran, and
how long it took, when it exits.

*A slice keeps its buffer.* An array is a view over a buffer, and a slice
is a view over the same one, so a small slice of a large array keeps all of
it alive, up to four times what the slice holds. `geng help performance`,
"What a slice costs", says when to copy.

*A string costs 48 bytes before its text*, where V8's cost 16 to 20. A
program that holds millions of short strings uses more memory natively:
16,384,000 strings built into an array take 943 to 1,011 MB, where node
takes 545 to 797 MB. The 128 one-character ASCII strings are shared and
allocate nothing.

*UTF-8.* A string is UTF-8, so Chinese, Japanese and Korean text takes
three bytes a character, where JavaScript's UTF-16 takes two.

*A large array copied costs more than on node*: 0.62 s against 0.22 s at
16,000 elements in one case measured, since Boehm grows its heap before its
first collections.

`geng help memory` says more about the collector and about what is freed
without it.

## Strings

`String.length` counts a string once and keeps the count. A string whose
count says it is all ASCII indexes, slices and drops in O(1), so a loop
over ASCII text by `String.slice`, `dropFirst` or `takeFirst` is linear,
and ahead of node.

*On other text, an index is O(n)*: a codepoint index is found by counting
UTF-8 from the start. A loop that indexes non-ASCII text is quadratic, as
it is on node, with a constant 1.0 to 1.6 times node's. Walk such text with
`String.popFirst`, which is O(1) on both.

*Strings are bytes to the operating system.* The runtime never sets a
locale, and every operating-system string in `os` has an `...AsBytes` form,
so a file name or an argument that is not UTF-8 is read exactly.

## Tasks and the `os` package

*One thread runs every task.* `Task.concurrent`, `race` and `map2` are
light-weight processes on it, as on JavaScript, and `Task.parallel` is
`Task.concurrent`: CPU-bound work does not spread across cores natively.
Only the BEAM gives `parallel` more than one core.

*A regular file's call holds the thread.* Reading or writing a file runs in
place, so every other task waits while it does: 1 ms for a cold 1.3 MB
file, 80 ms for 100 MB, and as long as a stalled network file system takes.
A `Time.every` fires that much late. A pipe, a socket and a FIFO's `open`,
`read` and `write` wait in the scheduler instead; `readFile` and
`writeFile` on a FIFO still hold the thread.

*A program on a terminal.* `Os.Process.spawn` with
`Terminal { columns, rows, utf8 }` starts a program as a terminal emulator
starts a shell: on a terminal of its own, in a session of its own.
`Process.terminal` gives this program's side, a handle read and written as
a pipe's is, waiting in the scheduler, and `Process.resize`. Its read
answers the end once the program and everything it left on the terminal
have ended, after every byte it wrote; closing it hangs the program up
(`SIGHUP`). `utf8` sets `IUTF8`, so that erasing a typed character erases
all its bytes; a terminal showing EUC-KR sets it `False`. A size is 1 to
65,535 each, and anything else fails before the program starts. `os` sets
no `TERM`: the program's variables are yours to give.

*Connections.* `Os.Net.connect permission { host, port }` looks the name up
on a thread, tries its addresses as RFC 8305 says (Happy Eyeballs: one
family and the other in turn, each 250 ms after the last), and answers the
first that connects, closing the rest. It has no timeout: race it against
`Process.sleep`, and what it had started is closed. A `Socket` is read and
written as a pipe is, with `read`, `write`, `writeSome` and `writable`;
`listen` and `accept` take connections. A failure's kind says
`ConnectionRefused`, `ConnectionReset`, `TimedOut`, `Unreachable`, or
`NotFound` for a name that names nothing. `Os.Random.bytes n` is `n` bytes
from the system's secure generator.

*A C row's blocking work goes on a thread of its own*, started with
`geng_thread_start`, and comes back through a *post*: the row opens one on
the program's thread, the thread sends it `malloc`'d messages, and the loop
hands each to the row's `ready` on the program's thread, which builds the
Geng values and answers. The thread must hold no Geng value, not even the
wait it answers: the collector moves and frees them without looking at it.
`geng.h` has the rules and the dozen lines a row takes.

*Order.* What `core` promises about order is in `Task.concurrent`'s and
`Console.write`'s documentation, and it is the same on every target:
results in the order the tasks were given, and no order between the effects
of tasks that do not wait for each other.

## Packages and externs

A package reaches C through `@extern(c, ...)` rows, whose implementations
are the package's `src/Ext/*.c`.

*A package names the C libraries it links* in its `geng.toml`, and a
native application may too:

```toml
[native]
pkg-config = ["xcb", "xcb-render"]
```

The build asks `pkg-config` (the one on `PATH`, or `GENG_PKG_CONFIG`) for
those modules' flags, compiles that package's C with their `--cflags`, and
links their `--libs` after every object. A module `pkg-config` does not
know is an error naming the package and the module. With devbox's toolchain
the libraries must come from Nix too: devbox's clang does not search
`/usr/include`, and its `pkg-config` reads `PKG_CONFIG_PATH`.

A library the system provides that has no `pkg-config` module, such as
Windows' `gdi32` or `user32`, is named under `libraries`, and linked as
`-l<name>` after every object and every module's libraries:

```toml
[native]
libraries = ["gdi32", "user32", "imm32"]
```

*A package's own flags* go in the same table: directories relative to its
`geng.toml`, passed as `-I` and `-L` with the package's directory in front,
and flags passed as they are. `c-flags` reach the package's C,
`cxx-flags` its C++, both after every flag of the build's own, and
`link-flags` the link, after every object:

```toml
[native]
include-directories = ["vendor/sdk/include"]
library-directories = ["vendor/sdk/lib"]
libraries = ["sdk"]
c-flags = ["-DSDK_STATIC"]
cxx-flags = ["-std=c++20"]
link-flags = ["-Wl,--as-needed"]
```

Each flag is one argument, so `-isystem` and its directory are two. A
directory outside the package, `/opt/sdk/include`, is refused under
`include-directories`, since a package is wherever it was fetched to; it
goes in `c-flags` as `-I/opt/sdk/include`.

*A Windows program with a window* is built for the GUI subsystem, so that
Windows opens no console beside it when it is started from the desktop. An
application says so; a package cannot, since it is linked into a program:

```toml
[native]
subsystem = "gui"
```

It is `"console"` when not given, and a Linux build does not read it. A GUI
program started from the desktop has no console, so what it writes to its
standard output goes nowhere: the write answers an error, and the program
goes on.

*`stream`, `crypto` and `node` have no `c` rows*, so a native program that
imports one is refused before any C is written, as
`EXTERNS DO NOT SERVE THE TARGET`, naming what it reached. `node` is the
node runtime's package; `os` is native's. `url` builds natively, its two
externs having Geng bodies.

*A `c` row is checked against how the program calls it.* The build compiles
each `src/Ext/*.c` with the prototype of every row the program calls after
it, so a row with a wrong number of arguments, a wrong scalar type, or a
plain function where the program calls a `Task` row, does not compile:

```
probe.native-build/geng_rows.h:14:20: error: conflicting types for 'probe_add_task'
.../src/Ext/probe.c:6:13: note: previous definition is here
```

*A record crosses as a pointer, which C reads through the header.* For each
record a row takes or answers, anywhere in its type, `geng_rows.h` has a
maker taking the fields in alphabetical order and a reader per field. A
record is named by its alias, with its module, and one with no alias by its
fields:

```geng
type alias Point =
    { x : Int, y : Int }

@externPure(c, "shapes_area")
area : Point -> Int
```

```c
#include "geng.h"
#include "geng_rows.h"

int32_t shapes_area(void *p) { return geng_Shapes_Point_x(p) * geng_Shapes_Point_y(p); }
/* and geng_Shapes_Point_new(x, y) makes one */
```

The readers are `static inline`, so a read costs what the program's own
does. The struct they read is in the header too, but its name, its order
and the word before it may change from one release to the next; only the
makers and readers are promised. A `Bool` field is a tag, `geng_true` or
`geng_false`, as it is at a row. A name two of them would spell the same,
such as the reader of a field named `new`, is defined for neither, and the
header says why.

A custom type whose module exposes its constructors has a constant per
constructor, a `_tag` reader answering one, and per constructor a `_new`
and a reader per field: `geng_Shapes_Shape_Rect_new`, and
`geng_Shapes_Shape_Rect_w` for a constructor whose one field is a record, or
`geng_Shapes_Shape_Circle_0` by position for another. An enumeration, a
type whose constructors have no fields, is a tag and has only the constants:
`geng_Win32_Icon_Shield`.

*Strings, bytes and arrays* are read and made with `geng.h`'s helpers,
which are promised as the makers and readers are; the structs behind them
are not:

| | read | make |
|---|---|---|
| `Bytes` | `geng_bytes_length(b)`, `geng_bytes_data(b)` | `geng_bytes_from(data, length)` |
| `String` | the same: its UTF-8 | `geng_string_from_utf8(data, length)`, NULL when not UTF-8; `geng_string_from_utf8_trusted` unchecked |
| `Array` | `geng_array_length(a)`, `geng_array_items(a)` | `geng_array_of_pointers(n)` then `geng_array_set_pointer(a, i, v)` for each; `geng_array_of(n, size)` for numbers |

A string's bytes are not NUL-terminated and may hold a NUL. An array's
items are its element's C type: `int32_t` for an `Int`, `double` for a
`Float`, `void *` for a `String` or a record. Every maker copies, so the
row keeps what it passed. Two rules come from the collector, which may run
whenever the row makes a value. It moves values, but not one the row is
holding in a variable, so a value the row still uses stays where it is; a
pointer into one, from `geng_bytes_data` or `geng_array_items`, is safe
across making values only while the value itself is still used after it,
and the simple rule is to copy out what you need first. And an array of
pointers is filled only through `geng_array_set_pointer`, which tells the
collector. A
row that answers `Maybe String` uses `geng_rows.h`'s makers:
`geng_Maybe_String_Just_new(s)` and `geng_Maybe_String_Nothing_new()`.

*A resource a row owns*, a database connection or a library's context, is
held in Geng as an `Extern.Handle`, wrapped in a type of the package's
own. The collectors leave alone a pointer they did not allocate, so a row
may answer a `malloc`'d one as it is. Nothing runs when Geng drops one,
though: a resource is closed by a row the program calls, or it is leaked.
The pattern is a box the collector does own around the pointer, emptied by
`close`, so that a use after it fails instead of reading freed memory, and
`Task.bracket`, so that it is closed however the work ends:

```c
typedef struct db_box { sqlite3 *db; } db_box;

geng_cancel db_open(void *path, geng_wait *wait) {
    sqlite3 *db = /* sqlite3_open_v2 ... */;
    db_box *box = geng_alloc_atomic(sizeof *box, GENG_HEADER_RAW(sizeof *box));
    box->db = db;
    geng_succeed(wait, geng_slot_P(box));
    return (geng_cancel) {0};
}

geng_cancel db_close(void *handle, geng_wait *wait) {
    db_box *box = handle;
    if (box->db != NULL) { sqlite3_close(box->db); box->db = NULL; }
    geng_succeed(wait, geng_slot_U(0));
    return (geng_cancel) {0};
}
```

```geng
type Database
    = Database Extern.Handle

withDatabase : String -> (Database -> Task Error a) -> Task Error a
withDatabase path use =
    Task.bracket (open path) close use
```

The box is atomic, since the pointer in it is not the collector's to
follow, and it is freed with the last `Database` that holds it. A forgotten
`close` leaks the connection and nothing else.

*C++.* A package's `src/Ext/*.cpp`, `*.cc` and `*.cxx` are C++, compiled
by `clang++`, or `GENG_CXX`, as C++17 unless `cxx-flags` says otherwise,
with the flags the C has and then `GENG_CXXFLAGS`. The C is compiled by the
C compiler as always, and a program with any C++ is linked by the C++
compiler, so its runtime library comes with it. A library with C++ exports
its own names alone. `geng.h` and `geng_rows.h` are C++ as well as C, so a
row reads and makes records, strings and arrays as the C above does. Each
row is `extern "C"`, and three rules are C++'s own:

```cpp
#include <stdexcept>
#include <string>
#include "geng.h"
#include "geng_rows.h"

extern "C" geng_cancel catalog_parse_count(void *text, geng_wait *wait) {
    try {
        std::string s(reinterpret_cast<const char *>(geng_bytes_data(text)), geng_bytes_length(text));
        geng_succeed(wait, geng_slot_I4(std::stoi(s)));
    } catch (const std::exception &) {
        const char why[] = "not a count";
        geng_fail(wait, geng_slot_P(geng_string_from_utf8(why, sizeof why - 1)));
    }
    return geng_cancel{};
}
```

- *No exception leaves a row.* One that reaches Geng's C ends the program
  (C++ calls `std::terminate`). Catch it in the row: a `Task` row answers it
  with `geng_fail`, a pure one with a value its type has room for.
- *No Geng value in a C++ container across making another.* A
  `std::vector<void *>` is memory the collector does not look at, and a
  value it holds may move or be freed when the row makes the next one. Make
  Geng values straight into a Geng array (`geng_array_of_pointers`, then
  `geng_array_set_pointer`), walking the C++ structure that holds your
  library's own data.
- *`geng_cancel{}`*, not C's `(geng_cancel) {0}`, answers "nothing to
  cancel".

A row defined without `extern "C"`, in a file that does not include
`geng_rows.h` first, does not compile: the header declares every row
`extern "C"` after the file, and C++ refuses the two linkages.

*Below that, a `c` row is trusted.* Every Geng value that is a pointer is
`void *` in the prototype, so passing a `String` where an `Array` was meant
compiles. A number where a pointer belongs is caught at the boundary and
ends the program, naming the extern. A wrong pointer, a record where a
`String` is declared, is read as the type says and can corrupt memory. A
`Bool` or a tag out of range answers wrong. Write a `c` row as carefully as
any C.

## Speed against node

Native beating node is a goal, not a promise. Where it holds:

| workload | native | node |
|---|---|---|
| a `Dict` threaded through a loop | 0.99 s | 1.44 s |
| counting words | 1.07 s | 2.59 s |
| `geng fmt` over real sources | 1.30 s | 4.19 s |
| the C backend compiling itself | 0.79 s | 2.32 s |
| `sin`, `log`, `^` and the rest of `Math` | 4 to 9 times faster | |

Where node is ahead, and why:

- many short strings, by the 48 bytes above (splitting short lines, 8.2 ms
  a round against 7.4 ms);
- indexing non-ASCII text, quadratic on both;
- a large array copied;
- decoding one long JSON string, 0.060 s against 0.042 s, its memory being
  the input's copies;
- a program that recurses very deep while allocating, whose minor
  collections each walk the deep stack.

## Building large or unusual sources

C compilers have limits Geng's syntax does not. Geng cuts the C it emits so
that the shapes it knows build in linear time: a long `if` chain or `when`
in a tail is cut into functions, and an expression is never nested past 64
levels. Two limits remain:

- a long `when` or `if` *not* in a tail, such as a 16,000-arm `when` on a
  `String` used as an argument, crashes clang's parser
  (`stack nearly exhausted`); gcc builds it;
- reading a field of a record with thousands of fields grows with the
  record in the build.

## A library for other programs

A build with `runtime = "host"` and no `main` is a shared library and a
header that C, Go or Python load. What its users must know:

- *Build it against an old C library.* One built by `devbox`'s compiler
  links glibc 2.42 and does not load on a host with 2.39. Built by the
  system's compiler it links only libc and libm and loads on that glibc and
  later.
- *One call at a time.* Calls from any number of threads are serialized by
  a lock. Each runs on the library's own 1 GiB stack, switched to on the
  caller's thread.
- *Forking.* A fork waits for a call in progress, but a child forked while
  another thread's call is inside a host callback finds the library
  `GENG_UNUSABLE`. Fork when no thread is in a callback, or spawn.
- *A string's bytes* from `_string_to_utf8` are good until its handle is
  released.
- *A crash inside the runtime's own slow path* makes the library answer
  `GENG_UNUSABLE` from then on, with the reason in `_last_error`.
- *A Python binding* must catch every exception in a callback,
  `KeyboardInterrupt` included, and range-check integers.
- No `Task` crosses the boundary, and every export is monomorphic.

## `geng test` natively

`geng test` runs a native project's tests with `test-runner-os`, and a test
that crashes, runs out of stack or out of memory fails alone. A crash
inside a collection is not caught, and ends the run with status 1.

## What differs from the other targets

Native output matches JavaScript's and the BEAM's, with one known
difference: a `let` value used at two types is computed once for each
natively, since the program is copied per type, so a `Debug.log` inside it
prints twice. Only `Debug` can show it, and an `--optimize` build refuses
`Debug`.
