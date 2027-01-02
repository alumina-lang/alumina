# Changelog

## Unreleased

### Language

- Functions can return [`impl` types](./docs/lang_guide.md#impl-return-types), e.g. `fn adder(n: i32) -> impl Fn(i32) -> i32`. The type is inferred from the body, and the protocols are checked. This allows functions to return closures.
- `for` loops accept `dyn` pointers to iterators, e.g. `&mut dyn Iterator<i32>`.
- `Self` is no longer a type parameter of protocols. It is always available in a protocol, and is not specified when the protocol is used:

  | Before | Now |
  | --- | --- |
  | `protocol Foo<Self, T>` | `protocol Foo<T>` |
  | `protocol Foo<Self: Bar<Self>>` | `protocol Foo: Bar` |
  | `fn f<T: Foo<T>>(t: T)` | `fn f<T: Foo>(t: T)` |
  | `impl Point { mixin Foo<Point>; }` | `impl Point { mixin Foo; }` |
  | `impl Pair { mixin<T: Foo<T>> Foo<Pair<T>>; }` | `impl Pair<T: Foo> { mixin Foo; }` |
  | `&dyn Foo<Self>` | `&dyn Foo` |
  | `x is Foo<T>` | `x is Foo` |

  The previous syntax is deprecated. It is still accepted, and is reported by the `self_confusion` lint.
- `std::typing::Self` is the `Self` of the enclosing protocol. It can be imported with another name, and shadowed by another declaration, which is reported by the `self_confusion` lint. Using it outside protocols is an error. Previously, it was an empty struct there.
- A `mixin` with a wrong number of type arguments is an error.
- Mixed-in functions can be used by path like those written in the `impl` block: with `impl W<T> { mixin Foo; }`, type arguments are inferred (`let w: W<i32> = W::make();`) or specified (`W::name::<i32>()`). If they are unknown, this is an error. Previously, they were `()`.

### Compiler

- `std::mem::read_volatile` and `write_volatile` are compiled to volatile loads and stores. Previously, `aluminac` compiled them to ordinary ones, which could be removed, merged, or evaluated at compile time.
- Programs for other platforms can be linked without configuration if [Zig](https://ziglang.org) or a GCC cross-compiler is installed. See [Cross-compilation](./README.md#cross-compilation). Previously, only Clang was supported.
- Fixed static initializers not running in Linux programs that are linked with LLD, e.g. with `CC="clang -fuse-ld=lld"`.
- `--run` and `--target-cpu native` can be combined with a `--target` that is equivalent to the host.
- The vendor in target triples is optional, e.g. `x86_64-linux-gnu`.
- Fixed `Self` in functions of protocols being replaced by another type after a use of a function of the same protocol by path (`Other::name()`), or a conversion to a `dyn` pointer of it. It was also wrong in generic functions used by path, and in functions of type parameters used as values (`let f = T::name;`).
- Fixed `$` identifiers outside of macros, and those that are not a parameter of the macro, being accepted or causing misleading errors.
- `alumina-boot`, the original compiler written in Rust, is removed, including its Docker image and support for platforms that only it could target, such as riscv64 Linux and Android. Version 0.2.0 is the last one that contains it. `aluminac` is built from source with an earlier release of itself, so Rust is not required. See [Bootstrapping](./docs/internals/README.md#bootstrapping).

### Installer

- Fixed `install.sh` accepting an archive on macOS if its checksum file is empty or malformed.

## 0.2.0

### Migrating from 0.1.0

- **Panics in threads:** a panic in any thread terminates the program, and `JoinHandle::join` returns the return value of the thread. Replace `t.join().unwrap()` with `t.join()`. `JoinError` and `thread::Builder::catch_panic` are removed. To handle a panic when joining the thread, catch it in the thread: `spawn(|| -> Result<i32, PanicInfo> { catch_panic(work) })`.
- **`Vector::truncate`** can only shorten the vector, which is checked in debug mode. After writing to `spare_capacity()`, use `set_len`. `StringBuf::truncate` is unchanged.
- **`HashMap` and `HashSet`:** the iteration order is different. `reserve` has no return value, and `rehash` takes the number of elements to reserve space for.
- **`DefaultHash`** produces different hashes. To use the previous hash function, specify `HashMap<K, V, std::hash::xxhash::Xxh64>`.
- **`zero_pad(n)`** includes the sign in the width: `(-5).zero_pad(4)` is `-005`. Previously, it was `-0005`.
- **Ranges:** only integer ranges can be iterated over. Iterating over `bool` and enum ranges is no longer supported.
- **macOS:** programs require macOS 14.4 or newer. An older `MACOSX_DEPLOYMENT_TARGET` is raised to 14.4.
- **`json` library:** missing and extra commas are rejected, e.g. `[1 2]` and `[,1]`, and the maximum nesting depth is 128.

### Compiler

- Programs can be compiled [to WebAssembly](./README.md#webassembly) with WASI (`--target wasm32-wasip1`). The `CC` environment variable selects the C compiler that is used for linking.
- `aluminac -S -masm=intel` emits x86 assembly in Intel syntax.
- Errors, warnings, hints, and `aluminac --help` have been reworded.
- References to zero-sized fields, elements, and `extern` statics have the actual address of the place, and `&*p` is equal to `p` for pointers to zero-sized types. Previously, the result was `std::mem::dangling`.
- Pointer arithmetic on zero-sized types is a no-op in constant evaluation, as at run time.
- Floating point literals with many digits have the correct value.

### Standard library

#### Threads and synchronization

- Added `sync::Lazy`, `OnceCell`, `Semaphore`, `WaitGroup`, `Barrier`, and `Mutex::lock_timeout`.
- Added `thread::Builder::name`, `Thread::name`, and `thread::available_parallelism`.
- `Event`, `Oneshot`, and `Once` are based on futexes and take up a single word. They also support threads that were not created by Alumina. `Once` is available in programs without threads.
- Changes to the system clock do not affect the timeouts of `CondVar::wait_timeout` and of the `send_timeout` and `recv_timeout` methods of channels.
- `sync::compiler_fence` no longer emits a machine instruction.
- Fixed a memory leak when detaching a thread that has already exited, and a use after free in `spawn_detached` and `Event::set`.

#### Panics

- Added `std::panicking::set_hook`, which registers a function that is called before a panic terminates the program, e.g. to write a crash log.
- If multiple threads panic, only the first one prints its message.
- The `PanicInfo` returned by `catch_panic` contains the formatted `message`. Previously, it pointed to arguments that were no longer valid.
- Panic messages with empty string arguments are printed in full.

#### Collections

- Added `collections::BTreeMap` and `BTreeSet`, which are sorted by key and support double-ended iteration, range queries (`map.range("a".."m")`), and `first`, `last`, `pop_first`, and `pop_last`.
- `HashMap` and `HashSet` are Swiss tables. Lookups are faster, especially for missing keys and in large tables, and repeated insertion and removal no longer degrades performance. The maximum load factor is 7/8 instead of 3/4, and the number of buckets is a power of two.
- `DefaultHash` is `std::hash::fold::FoldHash`, which is much faster for integers and short strings.
- `HashMap`: added `entry`, `get_or_insert_with`, `drain`, and `capacity`.
- `HashSet`: added `union`, `intersection`, `difference`, `drain`, and `capacity`.
- `Vector`: added `swap_remove`, `drain`, `dedup`, `resize`, and `set_len`. The minimum capacity of a non-empty vector is larger, which avoids reallocations for small vectors.
- `Deque`: added `insert`, `remove`, `truncate`, and `get_ref`, `front_ref`, `back_ref` with their `_mut` variants.
- `shrink_to_fit` supports empty collections. Previously, it could crash for `Vector`, leak memory for `HashMap`, and panic in debug mode for `Deque`. It also shrinks a `HashMap` with only a few elements.

#### Formatting and parsing

- Added formatting functions:
  - `scientific()` uses scientific notation, e.g. `1.5e3`.
  - `center` pads a value on both sides.
  - `.hex().uppercase()` and `.hex().with_prefix()` output `FF` and `0xff`.
  - `.debug().pretty()` outputs each field and element on its own line.
- `debug()` does not escape valid UTF-8 text.
- Added `parse_prefix` for numbers, which parses a number at the start of a string and returns the remainder: `f64::parse_prefix("1.5em")`.
- `f64::parse` accepts `infinity` and `+inf`, and is case-insensitive.
- Floating point numbers with many digits are parsed correctly. Parsing is about 10 times faster for typical numbers, and at least 100 times faster for numbers with many digits and a large exponent.
- Fixed a debug mode panic when formatting an empty string into a full buffer.

#### Memory and ranges

- Ranges support bounds of any type.
- Untyped ranges are inferred from `RangeOf<T>` parameters: `map.range(1..5)` for a map with `u64` keys, or `let x: u64 = rng.next(0..10)`.
- `slice::alloc(0)`, `alloc_zeroed(0)`, and `realloc(0)` return `slice::empty()` without allocating, and `slice::free` is a no-op for empty slices, including empty subslices of an allocated slice.

#### `libc` and `json`

- The `libc` bindings match the latest version of Rust's `libc` crate. The layout of packed structs is correct, which includes `epoll_event` on x86_64 and `kevent_t` on macOS.
- `json`: deeply nested input is an error. Previously, it caused a stack overflow. If an object contains duplicate keys, the last value is used, and the others are freed.

### Documentation

- `alumina-doc` has been rewritten on top of the compiler's frontend:
  - Links in doc comments are resolved with the compiler's name resolution. Unresolved links, unknown code block types, and unterminated code blocks are errors with a source location and, where possible, a hint.
  - Doc comments support tables, nested lists, block quotes, and links with inline code.
  - Platform-specific items show their `#[cfg(...)]` conditions. Declarations show the values of enum variants and short constants.
  - Items that are re-exported with a star import can be found under their shorter path, e.g. `libc::memcpy`.
  - Syntax highlighting no longer requires JavaScript, and the generated HTML is well-formed.
  - Command line options replace the environment variables; see `alumina-doc --help`.
- The documentation of the standard library, the guides, and the README have been revised.

## 0.1.0

The first release of `aluminac`, the self-hosted Alumina compiler. `aluminac` generates native code with LLVM 22 and supports Linux (x86_64 and aarch64, glibc and musl) and macOS (arm64). It replaces `alumina-boot`, which compiles to C, as the default compiler. `alumina-boot` is still used to bootstrap `aluminac` and to target other platforms.

### Migrating from `alumina-boot`

- `aluminac` outputs an executable instead of C code: `aluminac hello.alu -o hello`.
- The module path of a source file is optional and defaults to the file name. `main=hello.alu` still works.
- `--sysroot` is optional. By default, the compiler uses the standard library that it was installed with.
- `--debug` still enables debug mode, `#[cfg(debug)]`. Use `-g` for debug information, and `-O1` to `-O3` for optimization.
- Some programs that `alumina-boot` rejects are valid: `aluminac` infers more types, constants can point to other constants, and items nested in generic functions can use the generic parameters of the function.

### Language

#### Added

- The `#[track_caller]` attribute: panics in the function are reported at the location of the caller.
- Anonymous functions in macros.
- Any number of `const _` items, which are always evaluated. Use `const _: () = assert!(...);` for compile-time assertions.
- `extern "C"` functions with a body can be declared in generic functions and use their generic parameters. Their names no longer conflict with each other or with the C library. Use `#[export]` to export a function under its own name.
- `use` declarations in an `impl` block also apply to method calls: after `use std::string::trim;`, `text.trim()` is valid.
- `use module::*;` can import modules that are declared later, that import the current module, or that contain star imports themselves. A warning is reported if the module does not exist.
- Generic arguments of a type alias apply to associated functions: with `type Ints = Vector<i32>;`, `Ints::new()` returns a `Vector<i32>`.
- `#[allow(...)]` accepts multiple lints.
- Values of enum variants and array lengths in structs can be block expressions with local variables.
- `==` on structs with `DefaultEquatable`, and `as_ptr` on their fields, can be evaluated at compile time.

#### Changed

- In debug mode, array indexing is bounds checked, like slice indexing. Division by zero and shift overflow also panic.
- Array comparison uses the `equals` method of the element type. Enum comparison uses the `compare` method of the enum, if it has one, e.g. with `mixin LexicographicComparable<E>;`.
- Variables that are initialized with an untyped integer literal and used as an index have type `usize`.
- The type of an `if` or `switch` expression does not depend on the order of its branches: `if a { 0 } else { n }` has the type of `n`, and `if a { Option::none() } else { Option::some(1u8) }` has type `Option<u8>`.
- If `main` returns a `Result` with an integer value, that value is the exit code.
- Casts from floating point numbers to integers saturate.
- A `mixin` is an error if the type does not implement a method that the protocol requires. Previously, this caused a linker error if the method was used.
- In functions, declarations, named imports, and parameters take precedence over star imports. If multiple star imports provide the same name, the first one takes precedence.

#### Fixed

- References to literals and other rvalues in the initializers of statics and constants, e.g. `static X: &[i32] = &[1, 2, 3];`, have static lifetime. Previously, the pointers were invalid.
- A type whose definition depends on its own size, and a constant that contains the address of a `#[thread_local]` static, are reported as errors. Previously, the compiler crashed or generated an invalid program.
- `extern "C"` calls follow the C calling convention for structs that do not fit in the remaining registers, structs passed to variadic functions, and integers smaller than 32 bits.
- `std::mem::zeroed` clears all bytes of a union.
- Negative enum values keep their sign in casts.
- Dividing the smallest value of a signed integer type by -1 wraps, also in optimized programs.
- `alumina-boot` no longer hangs on star imports between modules that import each other.

### Standard library

#### Threads and synchronization

- Fixed deadlocks in `Channel` and `ThreadPool::bounded` with multiple waiting threads.

#### Panics

- In debug mode, panics print a backtrace. Invalid memory accesses and stack overflows are reported with a backtrace too, in all threads. Use `--cfg no_backtrace` to disable backtraces.

#### Collections

- `HashMap`: added `get_or_insert`, `contains_borrowed`, `keys`, `values`, and `==`. Enum keys with `DefaultEquatable` are compared by value; previously, they were compared by address.
- `HashSet`: added `is_subset`, `is_disjoint`, and `==`.
- In debug mode, inserting past the end of a `Vector` panics.
- `Deque`: added `get`, `front`, and `back`.
- `Vector` and `Deque` support `==` and `<`, and can be used as `HashMap` keys.

#### Strings, formatting, and parsing

- Added string functions: `lines`, `split_once`, `rsplit_once`, `split_whitespace`, `splitn`, `rfind`, `to_lowercase`, `to_uppercase`, `equals_ignore_case`, `is_alphabetic`, and `is_alphanumeric`.
- Added `precision(n)`, which sets the number of decimal places of a floating point number, and `pad_end`.
- `debug()` formats collections as lists and maps, and supports cyclic data structures.
- **Breaking:** `write!` and `writeln!` to a file or a socket return an `io::Result` with the underlying error instead of a `fmt::Result`. To convert the error, use `.map_err(std::fmt::Error::from::<std::io::Error>)`.
- Integer parsing accepts a leading `+` and rejects a sign without digits.
- Fixed infinite loops in `split("")` and `replace("", ...)`, multi-byte characters in `utf8_chars` and reverse iteration, and `print!("{{}}")` without arguments.

#### Regular expressions

- Matching follows leftmost-longest semantics, and capture groups refer to that match. Previously, some patterns matched the wrong text.
- `^` and `$` can be used anywhere in a pattern, and classes such as `\d` can be used in `[...]`.
- `Regex::compile` returns the reason and the position of an error. Invalid patterns such as `a)` are rejected.
- Patterns that would require a very large DFA are matched without one.

#### I/O, processes, and time

- Added `io::read_line`, `File::write_string`, `File::set_len`, `FileAttr::modified`, `OpenOptions::open`, `fs::rename`, `fs::exists`, `Path::join`, and `==` for `PathBuf`.
- Added `Command::current_dir` and `Command::output`, which captures the output of the process. `Command` searches `PATH` for the program.
- Added `Socket::bind` and `Socket::listen`. `TcpListener::bind` can reuse an address immediately after the previous process exits.
- Writing to a socket that was closed by the peer returns an error. Previously, the process was terminated by `SIGPIPE`.
- Added `time::unix_time` and `Duration::total_millis`.
- Fixed a compile error in `BufferedReader::read_exact`.

#### Memory, numbers, and iterators

- Added slice methods: `first`, `last`, `reverse`, `copy_from_slice`, and `windows`.
- Added iterator methods: `min_by_key`, `max_by_key`, `product`, and `partition`.
- Added `pow` for integers, and `saturating_add`, `to_le_bytes`, `from_be_bytes`, and related methods for unsigned integers.
- Added `Option::filter`, `Option::expect`, `Result::expect`, `Pcg32::from_u64`, and the `todo!` macro.
- Heap allocations respect `#[align]` values greater than 16 bytes.

#### Coroutines

- Arguments of a coroutine are preserved if the first `send` passes a value.
- A coroutine that is closed before it is started does not run.
- Coroutines can receive and yield values larger than 1 KB.
- A stack overflow in a coroutine panics instead of corrupting memory. A panic in a coroutine is attributed to the thread that runs it.

#### Platform support

- Fixed `FD_SET`, `CMSG_DATA`, `CPU_SET`, `major`, and similar functions in `libc`.

### Tools

- The compiler accepts directories: with `aluminac src -o program`, `src/net/http.alu` is the module `net::http`.
- `aluminac --run hello.alu` compiles and runs a program.
- `aluminac --check` reports errors and warnings without generating code, and also checks unused functions. `--diagnostics json` outputs them in a machine-readable format.
- Many errors include a hint with a suggested fix.
- New warnings for functions that return a pointer to a local variable, and for variables that are used before they are initialized.
- Unresolved imports in functions are errors, even if the import is not used.
- Errors and warnings are sorted by source location, and fewer errors are reported that are caused by a previous one.
- Optimized programs are faster and smaller, especially those that chain iterators. The compiler binary is 25% smaller.
- `aluminac main.alu -o main` no longer overwrites an existing `main.o`.
- The Visual Studio Code extension shows errors and warnings in the editor.
- `alumina-lldb` runs lldb with formatters for standard library types.
- Releases are relocatable archives. An installation script (`install.sh`) and container images are also available.
- New documentation: a [getting started guide](./docs/getting_started.md) and a [cookbook](./docs/cookbook.md).
