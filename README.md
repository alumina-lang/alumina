# Alumina Programming Language

Alumina is an imperative, general-purpose, statically typed, compiled system programming language.

Non-exhaustive list of distinguishing features:

- Module system and 2-pass compilation (no header files and forward declarations needed)
- Generics (duck-typed, similar to C++ templates but without SFINAE), protocols and mixins
  - Specialization is possible with `when` expressions
  - Opt-in dynamic polymorphism with dynamic dispatch ([`dyn` pointers](./examples/dyn.alu))
- Limited operator overloading (via `Equatable` and `Comparable` protocols)
- Block expressions
- Anonymous functions (including closures)
- Richer type system:
  - strong enums,
  - array slices,
  - named function types,
  - tuples,
  - first-class 0-sized types (unit/void, 0-sized arrays, structs with no fields, ...),
  - never type
- Hygienic expression macros
- [Stackful coroutines](./examples/coroutines.alu)
- [Compile-time constant evaluation](./examples/constants.alu) (including loops, function calls, etc.)
- [Unified call syntax](https://en.wikipedia.org/wiki/Uniform_Function_Call_Syntax) for functions and macros in scope
- [Defer expressions](./examples/defer_and_move.alu)
- [Compile-time reflection and meta-programming](./examples/reflection.alu)

Alumina is heavily inspired by Rust, especially in terms of syntax and standard library API. Unlike Rust, however, Alumina is not memory-safe and it requires manual memory management.

The compiler, `aluminac`, is written in Alumina and compiles to native code with LLVM.

# Quick links

- [Installation](#installation)
- [Getting started](./docs/getting_started.md)
- [Cookbook](./docs/cookbook.md): short answers to "how do I...?"
- [Language guide](./docs/lang_guide.md)
- [Library documentation](https://docs.alumina-lang.net)
- [Online compiler playground](https://play.alumina-lang.net)

# Motivating example

<!-- github, add syntax highlighting for Alumina pls -->
```rust
struct Stack<T> {
   data: &mut [T],
   len: usize,
}

impl Stack<T> {
   use std::mem::slice;

   fn new() -> Stack<T> {
      with_capacity(0)
   }

   fn with_capacity(capacity: usize) -> Stack<T> {
      Stack {
         data: slice::alloc(capacity),
         len: 0,
      }
   }

   fn reserve(self: &mut Stack<T>, additional: usize) {
      use std::cmp::max;

      if self.len + additional > self.data.len() {
         self.data = self.data.realloc(max(
            self.data.len() * 2,
            self.len + additional
         ));
      }
   }

   fn push(self: &mut Stack<T>, value: T) {
      self.reserve(1);
      self.data[self.len] = value;
      self.len += 1;
   }

   fn pop(self: &mut Stack<T>) -> T {
      self.len -= 1;
      self.data[self.len]
   }

   fn is_empty(self: &Stack<T>) -> bool {
      self.len == 0
   }

   fn free(self: &mut Stack<T>) {
      self.data.free();
   }
}

fn main() {
   let v: Stack<&[u8]> = Stack::new();
   defer v.free();

   v.push("Stack.\n");
   v.push("a ");
   v.push("am ");
   v.push("I ");

   while !v.is_empty() {
       print!("{}", v.pop());
   }
}
```

# Status

Alumina has two compilers:

- [`aluminac`](./src/aluminac), the compiler, is written in Alumina itself and compiles to native code with LLVM 22, with source-level debug information. It compiles itself (the bootstrap is checked to reach a fixpoint) and everything in this repository: the standard library, its tests and documentation examples, the tools and the examples.
- [`alumina-boot`](./src/alumina-boot), the original compiler, is written in Rust and compiles to C11 with GCC extensions (Clang works too). It bootstraps `aluminac`, and its C output runs on more platforms than `aluminac` targets.

`aluminac` targets Linux (x86_64 and aarch64), macOS (arm64) and [WebAssembly](#webassembly). On macOS, programs need version 14.4 or newer. The standard library works on Unixes; with `alumina-boot` it has also been used on riscv64 Linux and Android.

Finished:

- Parser (using Tree-sitter), name resolution, macro expansion
- Type checking, type inference and monomorphization
- Compile-time constant evaluation
- Code generation with LLVM (`aluminac`) and to C11 (`alumina-boot`)
- Source-level debugging: DWARF debug information with Alumina's names and types, and [lldb formatters](./tools/lldb) for the standard library
- A full-featured [standard library](https://docs.alumina-lang.net/std)
    - [heap-allocating collections](https://docs.alumina-lang.net/std/collections) (vector, hashmap, hashset, deque)
    - [iterator combinators](https://docs.alumina-lang.net/std/iter)
    - [string functions and formatting](https://docs.alumina-lang.net/std/string)
    - [spawning processes](https://docs.alumina-lang.net/std/process)
    - [standard, file and pipe I/O](https://docs.alumina-lang.net/std/io)
    - [multithreading](https://docs.alumina-lang.net/std/thread)
    - [synchronization primitives and atomics](https://docs.alumina-lang.net/std/sync)
    - [basic filesystem operations](https://docs.alumina-lang.net/std/fs)
    - [TCP/IP sockets](https://docs.alumina-lang.net/std/net)
    - [random number generation](https://docs.alumina-lang.net/std/random)
    - [unit testing framework](https://docs.alumina-lang.net/test)
    - [reflection](https://docs.alumina-lang.net/std/typing)

To be done:

- The standard library on non-Unix platforms (e.g. Windows)
- Compiler driver (something like Rust's `cargo`)
- A good story for third-party libraries (something like `crates.io` maybe?)
- Various rough edges, bugs and missing features

Full list of missing features, open questions, bugs and ideas for the future is in [MISSING.md](./MISSING.md). [CHANGELOG.md](./CHANGELOG.md) lists what is new.

# Installation

Don't want to install anything? Try https://play.alumina-lang.net, an online compiler playground.

`aluminac` needs a C compiler to link programs with (GCC or Clang; `xcode-select --install` on macOS). Everything else is in the archive. Download the one for your system from the [latest release](https://github.com/alumina-lang/alumina/releases/latest):

| System | Archive |
| --- | --- |
| Linux, x86_64 | `aluminac-<version>-x86_64-linux.tar.gz` |
| Linux, aarch64 | `aluminac-<version>-aarch64-linux.tar.gz` |
| Linux with musl (such as Alpine), x86_64 | `aluminac-<version>-x86_64-linux-musl.tar.gz` |
| Linux with musl (such as Alpine), aarch64 | `aluminac-<version>-aarch64-linux-musl.tar.gz` |
| macOS 15 or newer, Apple silicon | `aluminac-<version>-aarch64-macos.tar.gz` |

(Those without `musl` need glibc 2.35 or newer, as in Ubuntu 22.04 and Debian 12.) Unpack it into `/usr/local`:

```bash
sudo tar -xzf aluminac-0.1.0-x86_64-linux.tar.gz --strip-components=1 -C /usr/local
```

or anywhere else, such as `~/.local`, which does not need `sudo` (its `bin` has to be in your `PATH`). The compiler finds its standard library next to it, in `share`.

- To update or uninstall, first remove what is there: `sudo rm -r /usr/local/share/alumina /usr/local/share/aluminac /usr/local/bin/aluminac /usr/local/bin/alumina-lldb`.
- Each archive has a checksum: `sha256sum -c <archive>.sha256` (or `shasum -a 256 -c`).
- On macOS, unpack the archive with `tar` as above and not in Finder: macOS does not run programs from the internet that Finder unpacked.

Then:

```bash
echo 'fn main() { println!("Hello, world!"); }' > hello.alu
aluminac hello.alu -o hello
./hello
```

[Getting started](./docs/getting_started.md) goes on from here with a larger program, its tests and a Makefile; [Using the compiler](#using-the-compiler) has the compiler's options. [`tools/vscode-highlighting`](./tools/vscode-highlighting) is an extension for Visual Studio Code, with syntax highlighting and the compiler's errors.

## With the install script

[`install.sh`](./install.sh) does the same: it downloads the archive of the latest release for your system, checks it, unpacks it into `~/.alumina` and links the programs in `~/.local/bin`.

```bash
curl -fsSL https://raw.githubusercontent.com/alumina-lang/alumina/master/install.sh | sh
```

## With Docker or Podman

The images are for Linux, x86_64 and aarch64:

```bash
# With Podman
alias aluminac='podman run -v $(pwd):/workspace ghcr.io/alumina-lang/aluminac:latest'
# With Docker
alias aluminac='docker run -u $(id -u ${USER}):$(id -g ${USER}) -v $(pwd):/workspace ghcr.io/alumina-lang/aluminac:latest'

aluminac examples/hello_world.alu -o hello
./hello
```

The program is linked in the container (Ubuntu 24.04), so it runs on Linux with glibc 2.39 or newer. `ghcr.io/alumina-lang/alumina-boot` has `alumina-boot` (`alumina-boot hello_world=./examples/hello_world.alu -o hello.c`, then `cc hello.c -o hello`). The images are built from the [Dockerfile](./Dockerfile) (`docker build --target aluminac .`; `alumina-boot` is the default target).

# Building from source

This is for working on the compiler, or for systems without releases.

## Prerequisites

- A C compiler (GCC or Clang) and Make
- A Rust toolchain (`rustup install stable`), for `alumina-boot`
- LLVM 22 (e.g. `apt install llvm-22-dev` from [apt.llvm.org](https://apt.llvm.org), or `brew install llvm`). If `llvm-config-22` is not on your `PATH`, pass `LLVM_CONFIG=/path/to/llvm-config` to `make`.
- Node.js and the Tree-sitter CLI (`npm install -g tree-sitter-cli@0.26.5` or `cargo install tree-sitter-cli --version 0.26.5`)
- The Tree-sitter library:
  ```bash
  git clone https://github.com/tree-sitter/tree-sitter
  cd tree-sitter
  make
  sudo make install
  # sudo ldconfig
  ```
- Python 3, for the tests (and lldb, for the debug information tests)

On Alpine Linux, these are the packages (besides Rust and Tree-sitter), and `LLVM_CONFIG` is `/usr/lib/llvm22/bin/llvm-config`:

```bash
apk add gcc g++ musl-dev make bash coreutils curl git nodejs clang-libclang llvm22-dev llvm22-static zstd-dev zstd-static zlib-dev zlib-static python3
```

## Building

```bash
make
```

builds `alumina-boot`, bootstraps `aluminac` with it and leaves `./aluminac` (a link to `build/debug/aluminac`). `make RELEASE=1` builds an optimized compiler (`build/release/aluminac`).

`make dist` makes a release archive like the published ones: `aluminac` with LLVM linked statically, its standard library and `alumina-lldb`.

`make install` installs `aluminac`, its standard library and `alumina-lldb` into `PREFIX` (`/usr/local` by default; `DESTDIR` is supported). `alumina-boot` alone can be built with `make boot` (and installed with `make install-boot`).

# Using the compiler

```bash
aluminac examples/hello_world.alu -o hello_world
./hello_world
```

A program with several modules is given as all of its files. A file is the module of the same name, or the one given as `<module path>=<file>` (e.g. `my::module=./my/module.alu`); the program's `main` is in one of them.

Of a directory, all files are used, and are modules named after their path in it: with `aluminac src -o program`, `src/net/http.alu` is `net::http` and `src/net/mod.alu` is `net`. With `<module path>=<directory>`, they are in that module.

`aluminac` uses the standard library that it was installed (or built) with; `--sysroot` or the `ALUMINA_SYSROOT` environment variable give another one. Some useful options:

- `--run`: run the program too, without keeping it (`aluminac --run hello.alu -- argument`)
- `-O1`…`-O3`, `-Os`: optimization (none by default)
- `--target-cpu native`: code for this machine's processor (by default, it runs on any of the architecture)
- `--target <triple>`: for another platform. Programs are linked with `cc`, or what the `CC` environment variable says, which has to be a Clang for that
- `-g`: debug information (see [Debugging](#debugging))
- `--debug`: debug mode (`#[cfg(debug)]`, e.g. bounds checks, and backtraces when the program fails)
- `--check`: only look for errors, also in functions that the program does not use (`--diagnostics json` prints them for other programs, such as editors)
- `--test`: build the unit tests instead of the program (`main` is replaced by the test runner)
- `--cfg threading`: multithreading (e.g. [`examples/threading.alu`](./examples/threading.alu))
- `--cfg coroutines`: coroutines (e.g. [`examples/coroutines.alu`](./examples/coroutines.alu))
- `-Z deny-warnings`, `-Z allow-warnings`: warnings are errors, or not shown
- `--cfg <key>[=<value>]`: conditional compilation (`#[cfg(...)]`)
- `--emit-llvm`, `-S`, `-c`: LLVM IR, assembly (with `-masm=intel` in Intel's syntax) or an object file instead of a program

`aluminac --help` lists them all.

## WebAssembly

With `--target wasm32-wasip1`, programs run in WebAssembly runtimes that have [WASI](https://wasi.dev), such as Wasmtime and Node.js. They are linked by the clang of [wasi-sdk](https://github.com/WebAssembly/wasi-sdk):

```bash
CC=/opt/wasi-sdk/bin/clang aluminac --target wasm32-wasip1 hello.alu -o hello.wasm
wasmtime hello.wasm
```

The standard library works there, apart from what WASI does not have: threads, processes, sockets, coroutines, and `catch_panic`. `node tests/wasi.mjs tests.wasm` runs the unit tests of a program compiled with `--test`.

## Debugging

Compile with `-g` for debug information (DWARF; on macOS `aluminac` also runs `dsymutil`). Debuggers see Alumina's names: functions by their paths (`main::geometry::Square::area`, `std::collections::vector::Vector::push<i32>`, `main::main::{closure#0}`), types as they are written (`&[u8]`, `(i32, bool)`, `std::option::Option<i32>`), in backtraces, breakpoints (`b main::add`) and expressions. Symbols are C++-style (Itanium) mangled, so profilers and `nm -C` show the same names.

[`tools/lldb/alumina-lldb`](./tools/lldb) is lldb with formatters for the standard library's types:

```
(&[u8]) name = "hello"
(std::collections::vector::Vector<i32>) v = len=2 { [0] = 10, [1] = 20 }
(std::option::Option<i32>) some = some(7)
(std::collections::hashmap::HashMap<i32, &[u8], std::hash::fold::FoldHash>) m = len=1 { [0] = (1, "one") }
```

The formatters can also be loaded in any lldb with `command script import tools/lldb/alumina_lldb.py` (that also lets `step` enter the standard library, which lldb skips by default because C++'s is also `std::`).

# Contributing

Issues, pull requests, and feature requests are most welcome. [CONTRIBUTING.md](./CONTRIBUTING.md) has the practical side: setting up, which tests a change needs, and conventions.

## Repository layout

- [`src/aluminac`](./src/aluminac): the compiler; [`src/alumina-boot`](./src/alumina-boot): the bootstrap compiler
- [`sysroot`](./sysroot): the standard library (`std`) and libc bindings
- [`libraries`](./libraries): libraries used by the compiler and tools (Tree-sitter bindings, JSON)
- [`tools`](./tools): the documentation generator ([`alumina-doc`](./tools/alumina-doc)), lldb formatters, editor highlighting and development scripts
- [`common`](./common): the Tree-sitter grammar
- [`tests`](./tests), [`examples`](./examples), [`docs`](./docs)

## How the compiler works

[docs/internals](./docs/internals) has an overview of `aluminac`, for finding your way in its source.

## Tests

```bash
make test
```

runs the tests of the compiler, the standard library, the language, the libraries, the diagnostics and the debug information, and the documentation's (every example in the standard library's documentation is compiled and run). The examples in [`docs`](./docs) are compiled and run too. Each kind can be run separately, e.g. `make test-std`, `make test-docs` or `make test-guide`. `make check` runs everything CI does, including the bootstrap check (the compiler, compiled by itself, compiles itself to the same code), `alumina-boot`'s tests and the examples.

Standard library contributions are especially welcome! Ideas for contribution:

- Better / more performant algorithms and collections (sorting, ...)
- Port the standard library to other platforms (e.g. Windows) or libc implementations
- More test cases and documentation / example code for existing functionality

## Projects using Alumina

Needless to say, a great way to contribute to the project is to just use Alumina for your own programs and libraries. Submit a PR and add your project to the list:

- [timestamped](http://github.com/tibordp/timestamped) - A utility to record and replay the output of a program with timestamps.

