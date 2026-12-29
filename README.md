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
- [Cookbook](./docs/cookbook.md): short recipes for common tasks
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

- [`aluminac`](./src/aluminac) is the self-hosted compiler. It generates native code with LLVM 22, including debug information. It compiles itself, and the bootstrap process verifies that the result is a fixpoint.
- [`alumina-boot`](./src/alumina-boot) is the original compiler, written in Rust. It generates C11 code with GCC extensions, which Clang also supports. It is used to bootstrap `aluminac` and to target platforms that `aluminac` does not support.

`aluminac` supports the following targets:

- Linux (x86_64 and aarch64)
- macOS 14.4 or newer (arm64)
- [WebAssembly](#webassembly)

The standard library supports Unix-like systems. With `alumina-boot`, it has also been used on riscv64 Linux and Android.

Finished:

- Parser (using Tree-sitter), name resolution, and macro expansion
- Type checking, type inference, and monomorphization
- Compile-time constant evaluation
- LLVM (`aluminac`) and C11 (`alumina-boot`) backends
- Source-level debugging with DWARF debug information and [lldb formatters](./tools/lldb) for standard library types
- A full-featured [standard library](https://docs.alumina-lang.net/std)
    - [heap-allocating collections](https://docs.alumina-lang.net/std/collections) (vector, deque, hash map, B-tree map, ...)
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

- Standard library support for non-Unix platforms (e.g. Windows)
- Compiler driver (something like Rust's `cargo`)
- A good story for third-party libraries (something like `crates.io` maybe?)
- Various rough edges, bugs and missing features

Full list of missing features, open questions, bugs and ideas for the future is in [MISSING.md](./MISSING.md). For recent changes, see [CHANGELOG.md](./CHANGELOG.md).

# Installation

To try Alumina without installing anything, use the [online compiler playground](https://play.alumina-lang.net).

`aluminac` requires a C compiler (GCC or Clang) for linking. On macOS, install the Command Line Tools with `xcode-select --install`.

## Install script

[`install.sh`](./install.sh) downloads the latest release, verifies its checksum, installs it into `~/.alumina`, and creates symbolic links in `~/.local/bin`:

```bash
curl -fsSL https://raw.githubusercontent.com/alumina-lang/alumina/master/install.sh | sh
```

## Release archives

Download the archive for your platform from the [latest release](https://github.com/alumina-lang/alumina/releases/latest):

| Platform | Archive |
| --- | --- |
| Linux x86_64 (glibc 2.35 or newer) | `aluminac-<version>-x86_64-linux.tar.gz` |
| Linux aarch64 (glibc 2.35 or newer) | `aluminac-<version>-aarch64-linux.tar.gz` |
| Linux x86_64 (musl, e.g. Alpine) | `aluminac-<version>-x86_64-linux-musl.tar.gz` |
| Linux aarch64 (musl, e.g. Alpine) | `aluminac-<version>-aarch64-linux-musl.tar.gz` |
| macOS 15 or newer (Apple silicon) | `aluminac-<version>-aarch64-macos.tar.gz` |

Extract the archive into `/usr/local`:

```bash
sudo tar -xzf aluminac-0.2.0-x86_64-linux.tar.gz --strip-components=1 -C /usr/local
```

- **Other locations:** the archive can be extracted into any directory, e.g. `~/.local`. Add its `bin` directory to your `PATH`. The compiler locates the standard library relative to its executable.
- **Checksums:** to verify an archive, run `sha256sum -c <archive>.sha256`, or `shasum -a 256 -c <archive>.sha256` on macOS.
- **macOS:** extract the archive with `tar`, not with Finder. Gatekeeper blocks downloaded executables that were extracted with Finder.
- **Updating and uninstalling:** remove the previous version first:

  ```bash
  sudo rm -r /usr/local/share/alumina /usr/local/share/aluminac /usr/local/bin/aluminac /usr/local/bin/alumina-lldb
  ```

## Container images

Images are available for Linux on x86_64 and aarch64:

```bash
# With Podman
alias aluminac='podman run -v $(pwd):/workspace ghcr.io/alumina-lang/aluminac:latest'
# With Docker
alias aluminac='docker run -u $(id -u ${USER}):$(id -g ${USER}) -v $(pwd):/workspace ghcr.io/alumina-lang/aluminac:latest'

aluminac examples/hello_world.alu -o hello
./hello
```

Programs are linked in the container, which is based on Ubuntu 24.04, and require Linux with glibc 2.39 or newer.

The `ghcr.io/alumina-lang/alumina-boot` image contains `alumina-boot`. To build the images from the [Dockerfile](./Dockerfile), use `docker build --target aluminac .` or `docker build --target alumina-boot .`.

## First steps

```bash
echo 'fn main() { println!("Hello, world!"); }' > hello.alu
aluminac hello.alu -o hello
./hello
```

- [Getting started](./docs/getting_started.md) is a tutorial that covers a larger program, unit tests, and a Makefile.
- [Using the compiler](#using-the-compiler) describes the compiler options.
- [`tools/vscode-highlighting`](./tools/vscode-highlighting) is a Visual Studio Code extension with syntax highlighting and inline errors and warnings.

# Building from source

Build from source to work on the compiler, or if there is no release for your platform.

## Prerequisites

- A C compiler (GCC or Clang) and Make
- A Rust toolchain for `alumina-boot` (`rustup install stable`), unless you [build with an existing `aluminac`](#building-with-an-existing-aluminac)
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
- Python 3 for the tests, and lldb for the debug information tests

On Alpine Linux, install the following packages in addition to Rust and Tree-sitter, and set `LLVM_CONFIG` to `/usr/lib/llvm22/bin/llvm-config`:

```bash
apk add gcc g++ musl-dev make bash coreutils curl git nodejs clang-libclang llvm22-dev llvm22-static zstd-dev zstd-static zlib-dev zlib-static python3
```

## Building

```bash
make
```

This builds `alumina-boot`, bootstraps `aluminac`, and creates a symbolic link `./aluminac` to `build/debug/aluminac`.

| Command | Description |
| --- | --- |
| `make RELEASE=1` | Builds an optimized compiler, `build/release/aluminac`. |
| `make install` | Installs `aluminac`, the standard library, and `alumina-lldb` into `PREFIX` (default: `/usr/local`). `DESTDIR` is supported. |
| `make dist` | Builds a release archive, with LLVM linked statically. |
| `make boot` | Builds only `alumina-boot`. |
| `make install-boot` | Installs `alumina-boot`. |

## Building with an existing aluminac

An existing `aluminac` can be used instead of `alumina-boot`, so that Rust is not required. `make stage0` downloads a suitable release:

```bash
make stage0
make STAGE0=build/stage0/bin/aluminac
```

If there is no release for your platform, compile `aluminac` for it on another platform. See [Bootstrapping without alumina-boot](./docs/internals/README.md#bootstrapping-without-alumina-boot).

# Using the compiler

```bash
aluminac examples/hello_world.alu -o hello_world
./hello_world
```

For a program with multiple modules, pass all source files, or a directory:

| Argument | Modules |
| --- | --- |
| `file.alu` | The file is the module `file`. |
| `my::module=path/file.alu` | The file is the module `my::module`. |
| `src` | All `.alu` files in the directory, recursively. Modules are named after the path: `src/net/http.alu` is `net::http`, and `src/net/mod.alu` is `net`. |
| `my::module=src` | As above, nested in `my::module`. |

One of the modules must contain the `main` function.

By default, `aluminac` uses the standard library that it was installed or built with. To use a different one, specify `--sysroot` or set the `ALUMINA_SYSROOT` environment variable.

Common options:

| Option | Description |
| --- | --- |
| `--run` | Compiles and runs the program without keeping the executable, e.g. `aluminac --run hello.alu -- argument`. |
| `--check` | Reports errors and warnings without generating code. Unused functions are checked too. |
| `--diagnostics json` | Prints errors and warnings as JSON, e.g. for editors. |
| `-O1`, `-O2`, `-O3`, `-Os` | Optimization level. By default, optimizations are disabled. |
| `-g` | Emits debug information. See [Debugging](#debugging). |
| `--debug` | Enables debug mode, `#[cfg(debug)]`, which includes bounds checks and backtraces. |
| `--test` | Builds the unit tests. The test runner replaces `main`. |
| `--cfg <key>[=<value>]` | Sets a `cfg` key for conditional compilation. |
| `--cfg threading` | Enables multithreading, e.g. for [`examples/threading.alu`](./examples/threading.alu). |
| `--cfg coroutines` | Enables coroutines, e.g. for [`examples/coroutines.alu`](./examples/coroutines.alu). |
| `--target <triple>` | Compiles for another platform. See [Cross-compilation](#cross-compilation). |
| `--target-cpu native` | Optimizes for the CPU of the host. By default, programs run on any CPU of the target architecture. |
| `-Z deny-warnings`, `-Z allow-warnings` | Treats warnings as errors, or suppresses them. |
| `-c`, `-S`, `--emit-llvm` | Emits an object file, assembly, or LLVM IR instead of an executable. For Intel syntax, add `-masm=intel`. |

For a complete list, run `aluminac --help`.

## Cross-compilation

`aluminac` can compile programs for the following platforms on any other supported platform:

| Platform | Target |
| --- | --- |
| Linux (glibc) | `x86_64-unknown-linux-gnu`, `aarch64-unknown-linux-gnu` |
| Linux (musl) | `x86_64-unknown-linux-musl`, `aarch64-unknown-linux-musl` |
| macOS | `aarch64-apple-darwin` |
| WebAssembly | `wasm32-wasip1` |

Linking requires a C compiler that supports the target. [Zig](https://ziglang.org) supports all of them and includes the C libraries. If `zig` is in `PATH`, no configuration is required:

```bash
aluminac --target x86_64-unknown-linux-musl hello.alu -o hello
```

For Linux targets, a GCC cross-compiler such as `aarch64-linux-gnu-gcc` is preferred if one is installed. To use a different C compiler, set the `CC` environment variable, e.g. `CC="zig cc"` or `CC=/opt/wasi-sdk/bin/clang`.

## WebAssembly

With `--target wasm32-wasip1`, programs run in WebAssembly runtimes that support [WASI](https://wasi.dev), such as Wasmtime and Node.js. Linking requires Zig, or Clang from the [wasi-sdk](https://github.com/WebAssembly/wasi-sdk). See [Cross-compilation](#cross-compilation).

```bash
aluminac --target wasm32-wasip1 hello.alu -o hello.wasm
wasmtime hello.wasm
```

Threads, processes, sockets, coroutines, and `catch_panic` are not available on WebAssembly.

To run the unit tests of a program that was compiled with `--test`, use `node tests/wasi.mjs tests.wasm`.

## Debugging

To emit DWARF debug information, compile with `-g`. On macOS, `aluminac` also runs `dsymutil`.

Debuggers show functions with their full paths, e.g. `main::geometry::Square::area` or `std::collections::vector::Vector::push<i32>`, and types in Alumina syntax, e.g. `&[u8]` or `std::option::Option<i32>`. The same names can be used in breakpoints (`b main::add`) and expressions. Symbols use Itanium C++ name mangling, so profilers and `nm -C` can demangle them.

[`tools/lldb/alumina-lldb`](./tools/lldb) runs lldb with formatters for standard library types:

```
(&[u8]) name = "hello"
(std::collections::vector::Vector<i32>) v = len=2 { [0] = 10, [1] = 20 }
(std::option::Option<i32>) some = some(7)
(std::collections::hashmap::HashMap<i32, &[u8], std::hash::fold::FoldHash>) m = len=1 { [0] = (1, "one") }
```

To load the formatters in an existing lldb session, run `command script import tools/lldb/alumina_lldb.py`. The script also allows `step` to enter standard library functions, which lldb skips by default because the C++ standard library uses the same `std::` namespace.

# Contributing

Issues, pull requests, and feature requests are most welcome. See [CONTRIBUTING.md](./CONTRIBUTING.md) for the development setup, testing requirements, and conventions.

## Repository layout

- [`src/aluminac`](./src/aluminac): the compiler; [`src/alumina-boot`](./src/alumina-boot): the bootstrap compiler
- [`sysroot`](./sysroot): the standard library (`std`) and libc bindings
- [`libraries`](./libraries): libraries used by the compiler and tools (Tree-sitter bindings, JSON)
- [`tools`](./tools): the documentation generator ([`alumina-doc`](./tools/alumina-doc)), lldb formatters, editor highlighting and development scripts
- [`common`](./common): the Tree-sitter grammar
- [`tests`](./tests), [`examples`](./examples), [`docs`](./docs)

## How the compiler works

For an overview of the architecture of `aluminac`, see [docs/internals](./docs/internals).

## Tests

```bash
make test
```

This runs all tests of the compiler, the language, the standard library, and the libraries. It also compiles and runs the examples in the library documentation and in [`docs`](./docs).

Test suites can also be run separately, e.g. `make test-std`, `make test-docs`, or `make test-guide`. `make check` runs all checks that CI runs, which include the tests of `alumina-boot` and a check that `aluminac` reproduces itself.

Standard library contributions are especially welcome! Ideas for contribution:

- Better / more performant algorithms and collections (sorting, ...)
- Port the standard library to other platforms (e.g. Windows) or libc implementations
- More test cases and documentation / example code for existing functionality

## Projects using Alumina

Needless to say, a great way to contribute to the project is to just use Alumina for your own programs and libraries. Submit a PR and add your project to the list:

- [timestamped](http://github.com/tibordp/timestamped) - A utility to record and replay the output of a program with timestamps.

