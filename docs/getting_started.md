# Getting started with Alumina

This walks through writing, building, testing and debugging a small program: one that counts the words in a file. The [language guide](./lang_guide.md) explains the language itself, and [docs.alumina-lang.net](https://docs.alumina-lang.net) has the documentation of the standard library. For short answers ("how do I read a line?"), see the [cookbook](./cookbook.md).

## Install the compiler

There are releases for Linux (x86_64 and aarch64) and macOS (Apple silicon). Download the archive for your system from the [latest release](https://github.com/alumina-lang/alumina/releases/latest), unpack it anywhere and add its `bin` to your `PATH`. For example, on Linux on x86_64:

```bash
tar -xzf aluminac-0.1.0-x86_64-linux.tar.gz -C ~
export PATH="$HOME/aluminac-0.1.0-x86_64-linux/bin:$PATH"
aluminac --version
```

A C compiler has to be installed too, as it links the programs. The [README](../README.md#installation) says which archive is for which system, and has the other ways: an install script, container images and building from source.

## The first program

Put this in `hello.alu`:

```rust
fn main() {
    println!("Hello, world!"); // prints Hello, world!
}
```

Then compile and run it:

```bash
aluminac hello.alu -o hello
./hello
```

Or do both at once, without keeping the program: `aluminac --run hello.alu`. (Arguments for it go after `--`: `aluminac --run hello.alu -- one two`.)

If you know Rust, most of the syntax will be familiar; the semantics are closer to C:

- There is no borrow checker and there are no destructors. What is allocated is freed by hand, usually with `defer`.
- `&T` and `&mut T` are plain pointers, and nothing tracks what they point to.
- Assignment copies the bytes of a value. For a `Vector`, that is the pointer, the length and the capacity, not the elements.
- All variables can be changed: it is `let`, and never `let mut`.
- Strings are slices of bytes, `&[u8]`.
- Only code that is used is checked: a function that is never called may have type errors that nobody tells you about. Generic functions are checked for each type they are used with, like C++ templates.

```rust
use std::collections::Vector;

fn main() {
    let numbers: Vector<i32> = Vector::new();
    defer numbers.free(); // at the end of the function, however it ends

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

## A program that does something

Make a directory `wordcount`. Its main file, `main.alu`, reads the file that is named on the command line and prints the words that are most common in it:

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

- Functions that can fail return a `Result`. `?` takes the value out of one, or returns from the function with the error. The `defer`s before it still run.
- `text[..]` is a slice of the whole string: the `StringBuf` owns the memory, the slice only points to it.
- A number without a type is an `i32`, or an `f64` with a decimal point, unless what it is used for tells something else. `0usize` or `1.5f32` say which type it is. Lengths and positions are of type `usize`.
- The value of `main` is the exit code. (`main` can also return a `Result` itself. If it is an error, the program prints it and exits with 1.)

The words are counted in another file, `words.alu`. Each file is a module, named after the file, which is why `main.alu` can say `use words::count_words;`. There is nothing else to declare.

```rust,file=words.alu
use std::collections::{HashMap, Vector};
use std::cmp::{lex_compare, sort_by, Ordering};
use std::string::is_alphabetic;

/// The words in a text and how often each occurs, the most common first.
///
/// They are slices of the text, so it has to outlive them.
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
        // By the count, largest first, then alphabetically.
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

The compiler is given all the files of the program, in any order:

```bash
aluminac main.alu words.alu -o wordcount
./wordcount main.alu
```

## Test it

`--test` compiles the tests (the functions with `#[test]`) with a `main` that runs them:

```bash
aluminac --test main.alu words.alu -o wordcount-test
./wordcount-test
```

`./wordcount-test no_words` runs only the tests with that in their names or paths (such as `words::tests::`).

## Check it

`--check` only looks for errors and does not make a program, which is faster. It also finds errors in functions that nothing uses yet, which are not compiled otherwise:

```bash
aluminac --check main.alu words.alu
```

(Not in the tests, unless `--test` is given too.)

(What a generic function does with its parameters is only checked where it is used.) Errors and warnings go to the standard error stream; with `--diagnostics json`, they are printed for other programs to read, such as editors.

## Debug it

- `--debug` compiles in more checks, in particular of indices and slices that are out of bounds. Without it, `v[10]` in a vector of 3 is undefined behavior, as in C. When the program fails, by a panic, a null pointer or endless recursion, it also prints which functions were called. Use it during development.
- `-g` adds debug information, for lldb and gdb. `alumina-lldb` comes with the compiler: it runs lldb (which has to be installed) and also shows the standard library's types (such as `Vector` and `StringBuf`) by their contents.

```bash
aluminac -g --debug main.alu words.alu -o wordcount
alumina-lldb ./wordcount main.alu
```

Memory errors are C's too: on Linux, `valgrind` works on Alumina programs.

## A Makefile

There is no package manager or build tool yet. As a program is compiled as a whole, and usually in well under a second, a small `Makefile` does:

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

(Without `-O1` or higher, functions use much more of the stack. A program with very deep recursion may need the optimization to not run out of it.)

In larger programs, put the files in a directory and give the compiler that: with `aluminac src -o program`, `src/main.alu` is the module `main`, `src/net/http.alu` is `net::http`, and `src/net/mod.alu` is `net` itself. (A `-` in a name becomes `_`. Hidden directories and links to directories are left out.) A library is used in the same way, and can be put in a module: `aluminac src json=vendor/json -o program`. (Directories also work for `--test` and `--check`.)

## Use a C library

C functions are declared with `extern "C"` and called like any others. The types of C are in `libc`, which also has the declarations of the C standard library:

```rust,no_run
// zlib.alu
extern "C" fn zlibVersion() -> &libc::c_char;

fn main() {
    let version = std::ffi::CString::from_raw(zlibVersion());
    println!("zlib {}", version);
}
```

`--link-args` has what the linker needs (zlib comes with macOS; on Linux, install its development package, e.g. `zlib1g-dev`):

```bash
aluminac zlib.alu --link-args "-lz" -o zlib
```

## Where to go from here

- The [language guide](./lang_guide.md): macros, protocols, compile-time evaluation, reflection, coroutines
- The [examples](../examples)
- The [standard library](https://docs.alumina-lang.net)
- [An extension for Visual Studio Code](../tools/vscode-highlighting), which shows errors when a file is saved
- `aluminac --help`
- Something is wrong or missing? [Open an issue](https://github.com/alumina-lang/alumina/issues)
