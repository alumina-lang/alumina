# Getting started with Alumina

This tutorial covers writing, building, testing, and debugging a small program that counts the words in a file. See also:

- The [language guide](./lang_guide.md) for an explanation of the language features
- The [cookbook](./cookbook.md) for short examples of common tasks
- [docs.alumina-lang.net](https://docs.alumina-lang.net) for the documentation of the standard library

## Install the compiler

Prebuilt releases are available for Linux (x86_64 and aarch64) and macOS 15 or newer (Apple silicon).

1. Install a C compiler (GCC or Clang), which `aluminac` uses to link programs. On macOS, run `xcode-select --install`.
2. Download the archive for your system from the [latest release](https://github.com/alumina-lang/alumina/releases/latest).
3. Extract the archive into `/usr/local`, and verify the installation. For example, on x86_64 Linux:

```bash
sudo tar -xzf aluminac-0.2.0-x86_64-linux.tar.gz --strip-components=1 -C /usr/local
aluminac --version
```

The [README](../README.md#installation) lists the archives for all supported systems, and describes the other installation methods: the install script, container images, and building from source.

## Compile and run a program

Create a file named `hello.alu`:

```rust
fn main() {
    println!("Hello, world!"); // prints Hello, world!
}
```

Compile the program and run it:

```bash
aluminac hello.alu -o hello
./hello
```

Use `--run` to compile and run a program in one step, without keeping the executable. Arguments after `--` are passed to the program:

```bash
aluminac --run hello.alu
aluminac --run hello.alu -- one two
```

To compile programs for another platform, e.g. for Linux on macOS, see [Cross-compilation](../README.md#cross-compilation).

## Differences from Rust

The syntax is similar to Rust, but the semantics are closer to C:

- **Manual memory management:** there is no borrow checker, and there are no destructors. Heap allocations must be freed explicitly, usually with `defer`.
- **Pointers:** `&T` and `&mut T` are plain pointers without lifetimes. The compiler does not guarantee that they are valid.
- **Assignment:** assigning a value makes a shallow copy. Copying a `Vector` copies the pointer, the length, and the capacity, but not the elements.
- **Mutability:** all variables are mutable. There is no `let mut`.
- **Strings:** string literals are byte slices (`&[u8]`).
- **Type checking:** only code that is used is type-checked, so a function that is never called can contain type errors that are not reported. Use [`--check`](#check-for-errors) to find them. Generic functions are type-checked when they are monomorphized, like C++ templates.

```rust
use std::collections::Vector;

fn main() {
    let numbers: Vector<i32> = Vector::new();
    defer numbers.free(); // executed when the function returns

    for i in 0..5 {
        numbers.push(i * i);
    }
    numbers[0] = 100;

    for n in numbers {
        println!("{}", n);
    }
    println!("{} numbers", numbers.len()); // 5 numbers
}
```

## Write a larger program

Create a directory named `wordcount` for the program. The main file, `main.alu`, reads the file specified on the command line and prints the five most common words:

```rust,file=main.alu
use std::fs::{File, Path};
use std::io::Error;
use words::count_words;

fn run(path: &[u8]) -> Result<(), Error> {
    let text = File::read_to_string(Path::new(path))?;
    defer text.free();

    let counts = count_words(text[..]);
    defer counts.free();

    for (word, count) in counts[..std::cmp::min(counts.len(), 5)] {
        println!("{} {}", count, word);
    }
    Result::ok(())
}

fn main(args: &[&[u8]]) -> i32 {
    if args.len() != 2 {
        eprintln!("usage: {} <file>", args[0]);
        return 2;
    }

    let result = run(args[1]);
    if result.is_err() {
        eprintln!("{}: {}", args[1], result.unwrap_err());
        return 1;
    }
    0
}
```

- **Error handling:** functions that can fail return a `Result`. The `?` operator unwraps the value, or returns the error from the enclosing function. `defer` expressions that precede it are executed in both cases.
- **Strings:** `StringBuf` owns the memory of the string. `text[..]` is a slice of the entire string, and does not own any memory.
- **Numeric literals:** the type of a literal is inferred from the context, and defaults to `i32`, or to `f64` if the literal has a decimal point. Use a suffix to specify the type, e.g. `0usize` or `1.5f32`. Lengths and indices have the type `usize`.
- **Exit code:** the return value of `main` is the exit code of the program. `main` can also return a `Result`. In that case, an error is printed to the standard error stream, and the exit code is 1.

The function that counts the words is in a separate file, `words.alu`. Each file is a module with the same name as the file, so `main.alu` can import the function with `use words::count_words;`. Modules do not need to be declared.

```rust,file=words.alu
use std::collections::{HashMap, Vector};
use std::cmp::{lex_compare, sort_by, Ordering};
use std::string::is_alphabetic;

/// Returns the distinct words in the text and their number of occurrences, most frequent first.
///
/// The words are slices of `text`, so `text` must outlive the returned vector.
fn count_words(text: &[u8]) -> Vector<(&[u8], usize)> {
    let counts: HashMap<&[u8], usize> = HashMap::new();
    defer counts.free();

    let start = 0usize;
    for i in 0usize..=text.len() {
        if i == text.len() || !text[i].is_alphabetic() {
            if i > start {
                *counts.get_or_insert(text[start..i], 0) += 1;
            }
            start = i + 1;
        }
    }

    let result: Vector<(&[u8], usize)> = Vector::from_iter(&counts.iter());
    sort_by(result[..], |a: &(&[u8], usize), b: &(&[u8], usize)| -> Ordering {
        // Sort by count in descending order, then alphabetically.
        lex_compare!(b.1, a.1);
        a.0.compare(&b.0)
    });
    result
}

#[cfg(test)]
mod tests {
    #[test]
    fn test_count_words() {
        let counts = count_words("the cat, the dog and the bird");
        defer counts.free();

        assert_eq!(counts.len(), 5);
        assert_eq!(counts[0].0, "the");
        assert_eq!(counts[0].1, 3);
        assert_eq!(counts[1].0, "and");
    }

    #[test]
    fn test_no_words() {
        assert!(count_words("").is_empty());
        assert!(count_words(" 1, 2 ").is_empty());
    }
}
```

Pass all source files to the compiler, in any order:

```bash
aluminac main.alu words.alu -o wordcount
./wordcount main.alu
```

## Run the tests

Use `--test` to compile the unit tests, which are the functions with the `#[test]` attribute. The test runner replaces the `main` function of the program.

```bash
aluminac --test main.alu words.alu -o wordcount-test
./wordcount-test
```

To run only some of the tests, specify a part of the test name or its module path:

```bash
./wordcount-test no_words
./wordcount-test words::tests::
```

## Check for errors

Use `--check` to report errors and warnings without generating an executable. This is faster than compiling the program, and also type-checks functions that are not used:

```bash
aluminac --check main.alu words.alu
```

- Unit tests are only checked if `--test` is also specified.
- The body of a generic function is only type-checked for the type arguments that it is used with.
- Diagnostics are printed to the standard error stream. Use `--diagnostics json` to print them in a machine-readable format, e.g. for integration with an editor.

## Debug a program

- **Debug mode:** `--debug` enables additional runtime checks, such as bounds checks for arrays and slices. Without `--debug`, an out-of-bounds access is undefined behavior, as in C. In debug mode, programs also print a stack backtrace on a panic, an invalid memory access, or a stack overflow. Use debug mode during development.
- **Debug information:** `-g` generates debug information for LLDB and GDB.
- **LLDB formatters:** `alumina-lldb`, which is installed with the compiler, runs LLDB with formatters for standard library types, such as `Vector` and `StringBuf`. LLDB must be installed separately.

```bash
aluminac -g --debug main.alu words.alu -o wordcount
alumina-lldb ./wordcount main.alu
```

On Linux, you can use Valgrind to find memory errors, such as leaks and use after free.

## Automate the build with Make

Alumina does not have a build tool or a package manager yet. The compiler always compiles the entire program, which usually takes less than a second, so a short `Makefile` is sufficient for small programs:

```make
ALUMINAC ?= aluminac
SOURCES := $(wildcard *.alu)

wordcount: $(SOURCES)
	$(ALUMINAC) -O2 $(SOURCES) -o $@

wordcount-test: $(SOURCES)
	$(ALUMINAC) --debug -g --test $(SOURCES) -o $@

.PHONY: test clean
test: wordcount-test
	./wordcount-test

clean:
	rm -f wordcount wordcount-test
```

Without optimizations (`-O1` or higher), functions use significantly more stack space, so deeply recursive programs can overflow the stack.

## Organize a larger project

For programs with many files, pass a directory to the compiler instead of individual files. All `.alu` files in the directory and its subdirectories are compiled:

```bash
aluminac src -o program
```

The module path of each file is derived from its path in the directory:

| File | Module |
|---|---|
| `src/main.alu` | `main` |
| `src/net/http.alu` | `net::http` |
| `src/net/mod.alu` | `net` |

- A `-` in the name of a file or directory is replaced with `_` in the module name.
- Hidden files, hidden directories, and symbolic links to directories are ignored.

To use a library, pass its directory as well. Specify a module path to place the library in a module:

```bash
aluminac src json=vendor/json -o program
```

Directories can also be used with `--test` and `--check`.

## Use a C library

Declare C functions with `extern "C"`, and call them like any other function. The `libc` module contains the C types and declarations for the C standard library.

```rust,no_run
// zlib.alu
extern "C" fn zlibVersion() -> &libc::c_char;

fn main() {
    let version = std::ffi::CString::from_raw(zlibVersion());
    println!("zlib {}", version);
}
```

Use `--link-args` to pass additional arguments to the linker. This example requires zlib, which is included with macOS. On Linux, install the development package, e.g. `zlib1g-dev`.

```bash
aluminac zlib.alu --link-args "-lz" -o zlib
```

See [foreign functions](./lang_guide.md#foreign-functions) in the language guide for more details.

## Next steps

- Read the [language guide](./lang_guide.md) to learn about macros, protocols, constant evaluation, reflection, and coroutines.
- Browse the [examples](../examples) and the [standard library documentation](https://docs.alumina-lang.net).
- Install the [Visual Studio Code extension](../tools/vscode-highlighting) for syntax highlighting, and errors and warnings in the editor.
- Run `aluminac --help` for a list of all compiler options.
- To report a bug or request a feature, [open an issue](https://github.com/alumina-lang/alumina/issues).
