# Changelog

## 0.1.0 (not released yet)

The first release of `aluminac`, the Alumina compiler written in Alumina. It compiles to native code with LLVM 22, for Linux (x86_64 and aarch64, with glibc or musl) and macOS (arm64), and replaces `alumina-boot`, which compiles to C, as the compiler to use. `alumina-boot` stays, to build `aluminac` from nothing and for other platforms.

If you have used `alumina-boot`:

- `aluminac` makes a program, not C: `aluminac hello.alu -o hello`. Files can be given without their module (`main=hello.alu` still works).
- The standard library is found without `--sysroot`.
- `--debug` still means debug mode (`#[cfg(debug)]`). Debug information is `-g`, optimization `-O1` to `-O3`.
- It accepts more: more types are inferred, constants can point to other constants, and items in generic functions can use their parameters.

### Language

- `#[track_caller]`: a panic in a function that has it is reported where the function was called.
- Array indexes are checked in debug mode, like those of slices, and so are divisions by zero and shifts by too many bits.
- Macros can use anonymous functions.
- Arrays are compared with the `equals` of their elements.
- Enums are compared with their own `compare`, if they have one: with `mixin LexicographicComparable<E>;`, `E::A < E::B`.
- A variable that is initialized with a number without a type and used as an index is a `usize`.
- The integer in a `Result` that `main` returns is the exit code.
- There can be any number of `const _`, which are always evaluated: `const _: () = assert!(...);` checks something at compile time.
- Floating point numbers that do not fit into the integer that they are cast to become the nearest one.
- `std::mem::zeroed` clears all of a union, also with `alumina-boot` and C compilers that only clear the member initialized last.
- The type of an `if` or a `switch` does not depend on the order of its branches: `if a { 0 } else { n }` has the type of `n`, and `if a { Option::none() } else { Option::some(1u8) }` is an `Option<u8>`.
- A `use` inside an `impl` is there for the methods too: `use std::string::trim;`, and then `text.trim()`.
- A type whose size is needed to define it, and a constant with the address of a `#[thread_local]`, are errors. They used to end the compiler, or make programs that crash.
- Structs are passed to and from C functions as C does it also when the registers for arguments run out and to variadic functions, and so are integers of less than 32 bits.
- Functions with `extern "C"` and a body can be in generic functions and use their parameters, and have the same name as another one or as one of the C library. `#[export]` gives them their name for C.
- `==` of structs with `DefaultEquatable`, and `as_ptr` of their fields, work in constants.
- `#[allow(...)]` takes several lints.
- `use module::*;` also works for a module that is declared later, imports this one, or has star imports itself, and there is a warning if there is no such module. In a function, a star import does not hide what the same block declares or imports by name nor a parameter, and of several ones the first has precedence. The module that a star import names is looked for without other star imports first. `alumina-boot` took forever when a few modules imported each other.
- `static X: &[i32] = &[1, 2, 3];` and the like: literals and other values that `&` is applied to in the initializer of a static or a constant last as long as it does. The pointers used to be invalid.
- A `mixin` is an error if the type lacks a method that the protocol requires. The linker used to find that out, if the method was used.
- `type Ints = Vector<i32>;`: `Ints::new()` makes a `Vector<i32>`, if the call does not say everything itself. This includes parameters with a default.
- Values of `enum` members, and lengths of arrays in structs, can be blocks with variables, also with `alumina-boot`.
- `&*p` is `p` also for pointers to zero-sized types, as with `alumina-boot`. It used to be the address that `std::mem::dangling` returns.
- A reference to a zero-sized field or element points to where it is in the struct, tuple, union or array, and one to a zero-sized `extern` static to the linker's symbol, also with `alumina-boot`. They used to be what `std::mem::dangling` returns, as for variables.
- Adding to a pointer to a zero-sized type does nothing in constants either: `p + 1 == p`, as at run time and with `alumina-boot`.
- Negative values of an `enum` stay negative in casts, and the smallest integer divided by -1 is itself, also in optimized programs.

### Standard library

- New: `first`, `last`, `reverse` and `copy_from_slice` of slices; `Pcg32::from_u64`; `==` for `PathBuf`; `lines`, `split_once`, `split_whitespace`, `to_lowercase`, `to_uppercase`, `equals_ignore_case`, `is_alphabetic` and `is_alphanumeric` for strings; `min_by_key` and `max_by_key` of iterators; `File::write_string`; `pow` of integers; `Option::filter`, and `expect` of `Option` and `Result`; `HashMap::get_or_insert`, `contains_borrowed`, `keys` and `values`; `get`, `front` and `back` of `Deque`; `Path::join`; `todo!`; `saturating_add`, `to_le_bytes`, `from_be_bytes` and the like of unsigned integers; `HashSet::is_subset` and `is_disjoint`; `==` for `HashMap` and `HashSet`; `rfind` and `rsplit_once` for strings; `FileAttr::modified`; `fs::rename` and `fs::exists`; `OpenOptions::open`; `windows` of slices; `splitn` for strings; `product` and `partition` of iterators; `Command::current_dir`, and `Command::output`, which collects what a program writes; `io::read_line`; `fmt::pad_end`; `time::unix_time` and `Duration::total_millis`.
- A panic in any thread ends the program, and `JoinHandle::join` returns what the thread's function returned: `t.join()` instead of `t.join().unwrap()`. `JoinError` and `thread::Builder::catch_panic` are gone. To have the panic when the thread is joined, catch it there: `spawn(|| -> Result<i32, PanicInfo> { catch_panic(work) })`.
- `std::panicking::set_hook` sets a function that is called before a panic ends the program, e.g. to write a crash log. If several threads panic, only the first one prints its message.
- The `PanicInfo` that `catch_panic` returns has the `message` of the panic. It used to point to arguments that were no longer there.
- Detaching a thread that has already ended frees all of it, and `spawn_detached` does not write to memory of a thread that has.
- Setting the system's clock does not change how long `CondVar::wait_timeout` (and `recv_timeout` and `send_timeout` of channels) waits, and `sync::compiler_fence` is not an instruction anymore.
- `Event`, `Oneshot` and `Once` are a single word in memory that threads sleep on. Threads that Alumina did not create can wait for them too, `Event::set` does not use memory of a thread that has ended, and `Once` works in programs without threads.
- New in `std::sync`: `Lazy`, a value that is made when it is first needed, and `OnceCell`, a place for one that is set once; `Semaphore`, `WaitGroup` and `Barrier`; `Mutex::lock_timeout`. In `std::thread`: `Builder::name` and `Thread::name`, and `available_parallelism`.
- Programs need macOS 14.4 or newer, which is also what they are linked for if `MACOSX_DEPLOYMENT_TARGET` is older.
- `Channel` and `ThreadPool::bounded` do not get stuck when several threads wait.
- A coroutine keeps its arguments when the first `send` has a value, does not run if it is closed before it was started, and can receive and yield values of more than 1 KB.
- `Regex::compile` says what is wrong with a pattern, and where. It accepted some that are not valid, such as `a)`.
- Regular expressions find the leftmost match, and the longest of those that begin there; `^` and `$` can be anywhere in a pattern, `\d` and the like in `[...]`, and groups are those of the match. A number of patterns matched something else.
- Regular expressions that would need a very large table are matched without one.
- `precision(n)` formats floating point numbers with a number of digits.
- `scientific()` formats them as `1.5e3`, `center` pads on both sides, `.hex().uppercase()` and `.hex().with_prefix()` write `FF` and `0xff`, and `.debug().pretty()` writes each field and element on its own line.
- `parse_prefix` of numbers parses the one that a string begins with, and returns the rest: `f64::parse_prefix("1.5em")`. `f64::parse` accepts `infinity`, `+inf` and any mix of upper and lower case.
- `zero_pad(n)` counts the sign: `(-5).zero_pad(4)` is `-005`. It was `-0005`.
- `debug()` prints text that is not ASCII as it is. Only bytes that are not valid UTF-8, and control characters, are escaped.
- `debug()` prints collections as lists and maps, and structures that contain themselves.
- `write!` and `writeln!` to a file or a socket return an `io::Result`, with the error of the stream. It used to be a `fmt::Result`: where that is needed, use `.map_err(std::fmt::Error::from::<std::io::Error>)`.
- Enums as keys of a `HashMap`, with `DefaultEquatable`, are found. They used to be compared by their addresses.
- Writing to a socket that the other end has closed is an error. It used to end the program with a signal.
- `Vector` and `Deque` can be compared with `==` and `<`, and be keys of a `HashMap`.
- `TcpListener::bind` can use an address again right after a program that did has ended; `File::set_len`, `Socket::bind` and `Socket::listen`; integers are parsed with a `+` too, and a sign alone is an error; characters of several bytes are right when a string is read from its end.
- Inserting past the end of a `Vector` panics in debug mode.
- `Vector::swap_remove`, `drain`, `dedup`, `resize` and `set_len`. `Vector::truncate` only shortens the vector, which is checked in debug mode: `set_len` sets the length after writing to `spare_capacity()`. (`StringBuf::truncate` still does both.) A `Vector` that needs more space gets it for a few elements at least, instead of 1 and then 2.
- `Deque::insert`, `remove` and `truncate`, and pointers to its elements: `get_ref`, `front_ref`, `back_ref`, and the same with `_mut`.
- `shrink_to_fit` works for collections that are empty: `Vector` could end the program, `HashMap` leaked its memory, and `Deque` panicked in debug mode, as did making one from an iterator without any elements. It also shrinks a `HashMap` with only a few elements.
- `HashMap` and `HashSet` are Swiss tables: they are faster, above all when a key is not found and with many elements, use at most 7/8 of the buckets instead of 3/4, and do not get slower when elements are removed and inserted over and over. The number of buckets is a power of two. The order of the elements is a different one, `reserve` returns nothing, and `rehash` takes the number of elements to have space for.
- `DefaultHash` is a new hash, `std::hash::fold::FoldHash`, which is a lot faster for integers and short strings. The previous one is still there: `HashMap<K, V, std::hash::xxhash::Xxh64>`.
- `HashMap::entry`, `get_or_insert_with`, `drain` and `capacity`, and `HashSet::union`, `intersection`, `difference`, `drain` and `capacity`.
- `collections::BTreeMap` and `BTreeSet` keep their elements in ascending order of the keys: iterators from both ends, the elements in a `range` of keys (`map.range("a".."m")`), and `first`, `last`, `pop_first` and `pop_last`.
- Ranges can have bounds of any type, not only integers, though only those of integers can be iterated over. (A `for` loop over a range of anything else with both bounds, such as `0.0..1.0`, ended the compiler with an internal error; those of `bool` and enums used to work.)
- An untyped range has the type that a function with a `RangeOf<T>` parameter takes: `map.range(1..5)` for a map with `u64` keys, or `let x: u64 = rng.next(0..10)`.
- `slice::free` does nothing for empty slices, and `slice::alloc(0)`, `alloc_zeroed(0)` and `realloc(0)` return `slice::empty()` instead of allocating. (Freeing an empty part of an allocated slice does not free anything, either.)
- In debug mode, panics print the functions that were called, with their names and without any library, and so do uses of null and other invalid pointers and stack overflows, in all threads, which used to end the program without a word. (`--cfg no_backtrace` turns this off.)
- Panics with an empty string in their message print all of it: `panic!("[{}]", "")` panicked again after the `[`.
- Formatting an empty string into a buffer that is exactly full is not a panic in debug mode: `format_in!(&buf, "hello{}", "")` with 5 bytes.
- `Command` finds programs by their name in `PATH`.
- Values with an `#[align]` of more than 16 bytes are aligned on the heap too.
- The bindings in `libc` are those of the newest version of Rust's `libc` crate, and structs that are packed in C are packed: `epoll_event` on x86_64, and `kevent_t` and others on macOS, had the wrong size.
- `split("")` and `replace("", ...)` end; a coroutine that overflows its stack panics instead of corrupting memory; `utf8_chars` prints all of the characters; the panics of threads are printed; `FD_SET`, `CMSG_DATA`, `CPU_SET`, `major` and others in `libc` work; `BufferedReader::read_exact` compiles; `print!("{{}}")` without arguments prints `{}`; a panic in a coroutine that runs in a thread is that of the thread.
- Floating point numbers with many digits are parsed right, also in source code: `0.5` followed by 1000 more digits was almost 0. Close to the largest numbers, 70 digits were enough for that.
- Parsing floating point numbers is much faster: about 10 times for those such as `1234.56`, and 100 times and more for those with many digits and a large exponent.
- The `json` library accepts no missing or additional commas (`[1 2]`, `[,1]`), and arrays and objects nested up to 128 deep: more was a stack overflow. The last one of several members with the same name counts, and the others are freed.

### Tools

- `alumina-doc` has been rewritten on top of the compiler's frontend:
  - Links in doc comments are resolved with the compiler's name resolution. Unresolved links, unknown code block types, and unterminated code blocks are errors with a source location and, where possible, a hint.
  - Doc comments support tables, nested lists, block quotes, and links with inline code.
  - Platform-specific items show their `#[cfg(...)]` conditions. Declarations show the values of enum variants and short constants.
  - Syntax highlighting no longer requires JavaScript, and the generated HTML is well-formed.
  - Command line options replace the environment variables; see `alumina-doc --help`.
- Many errors come with a hint of what to write instead, and warnings tell when a function returns a pointer to one of its variables (or an iterator that has one), or reads a variable that has no value yet.
- An import that does not exist is an error in functions too, also if it is not used.
- Errors and warnings are in the order of the source, and what only follows from an error before is left out more often.
- Optimized programs are faster, such as those with chains of iterators, and smaller. The compiler itself is a quarter smaller.
- The compiler leaves other object files alone: `aluminac main.alu -o main` used to overwrite `main.o`.
- The compiler takes directories: with `aluminac src -o program`, `src/net/http.alu` is the module `net::http`.
- `aluminac --run hello.alu` compiles and runs a program.
- `aluminac --check` only looks for errors, also in functions that are not used, and `--diagnostics json` prints them for other programs to read.
- The extension for Visual Studio Code shows them in the editor.
- `aluminac -S -masm=intel` writes assembly for x86 in Intel's syntax.
- Releases are archives that can be unpacked anywhere. There are an install script (`install.sh`) and container images too.
- `alumina-lldb` is lldb with formatters for the standard library's types.
- A [getting started guide](./docs/getting_started.md) and a [cookbook](./docs/cookbook.md).
- Programs can be compiled [to WebAssembly](./README.md#webassembly), with WASI (`--target wasm32-wasip1`). `CC` says which C compiler links programs.
