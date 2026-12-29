# Alumina cookbook <!-- omit from toc -->

This is a collection of short examples for common tasks. Examples without a `main` function can be pasted into the body of `main`. See also:

- [Getting started](./getting_started.md) for a tutorial with a complete program
- The [language guide](./lang_guide.md) for an explanation of the language features
- [docs.alumina-lang.net](https://docs.alumina-lang.net) for the documentation of the standard library

Contents:

- [Strings](#strings)
  - [Search, split, and compare strings](#search-split-and-compare-strings)
  - [Build a string](#build-a-string)
  - [Work with characters](#work-with-characters)
  - [Format and join strings](#format-and-join-strings)
  - [Parse numbers](#parse-numbers)
  - [Align, pad, and format values](#align-pad-and-format-values)
- [Input and output](#input-and-output)
  - [Read lines from standard input](#read-lines-from-standard-input)
  - [Prompt for input](#prompt-for-input)
  - [Read and write files](#read-and-write-files)
  - [List, create, and remove directories](#list-create-and-remove-directories)
  - [Read command line arguments](#read-command-line-arguments)
- [Collections](#collections)
  - [Use a growable array](#use-a-growable-array)
  - [Use a hash map or a hash set](#use-a-hash-map-or-a-hash-set)
  - [Use a sorted map](#use-a-sorted-map)
  - [Transform, filter, and search with iterators](#transform-filter-and-search-with-iterators)
  - [Compute the union, intersection, and difference of sets](#compute-the-union-intersection-and-difference-of-sets)
- [Types](#types)
  - [Make a type comparable and hashable](#make-a-type-comparable-and-hashable)
  - [Make a type printable](#make-a-type-printable)
  - [Define a tagged union](#define-a-tagged-union)
  - [Implement an iterator](#implement-an-iterator)
- [Memory](#memory)
  - [Allocate memory on the heap](#allocate-memory-on-the-heap)
  - [Implement a linked data structure](#implement-a-linked-data-structure)
  - [Free a collection and its elements](#free-a-collection-and-its-elements)
- [Errors](#errors)
  - [Return and handle errors](#return-and-handle-errors)
  - [Return an error from `main`](#return-an-error-from-main)
- [System](#system)
  - [Call a C function](#call-a-c-function)
  - [Run another program](#run-another-program)
  - [Read environment variables](#read-environment-variables)
  - [Measure time and generate random numbers](#measure-time-and-generate-random-numbers)
  - [Write a TCP server](#write-a-tcp-server)
- [Threads](#threads)
  - [Run code in other threads](#run-code-in-other-threads)
  - [Share data between threads](#share-data-between-threads)
  - [Initialize a static lazily](#initialize-a-static-lazily)
  - [Send values between threads](#send-values-between-threads)
  - [Limit concurrency](#limit-concurrency)
  - [Use a thread pool](#use-a-thread-pool)

# Strings

## Search, split, and compare strings

A string is a slice of bytes (`&[u8]`). String functions are in [`std::string`](https://docs.alumina-lang.net/std/string), and can be called as methods if they are imported:

```rust
use std::string::{contains, lines, replace, split_once, split_whitespace, starts_with, trim};

let text = "  name: Ada\nborn: 1815  ";
for line in text.trim().lines() {
    let (key, value) = line.split_once(": ").unwrap();
    println!("{} is {}", key, value); // name is Ada
}

for word in "one  two\tthree".split_whitespace() {
    println!("{}", word); // one
}

assert!("hello".starts_with("he") && "hello".contains("ll"));
assert_eq!("hello".len(), 5);
assert_eq!("hello"[1..3], "el");
assert!("abc" == "abc" && "abc" < "abd");

let shouted = "a-b-c".replace("-", "!");
defer shouted.free();
assert!(shouted[..] == "a!b!c");
```

## Build a string

[`StringBuf`](https://docs.alumina-lang.net/std/string/StringBuf.html) is a growable string that owns its memory. It is also the return type of functions that create a new string, such as `replace`. Use `s[..]` to get a slice of the entire string, e.g. to pass it to the functions in `std::string` or to compare it with another string.

```rust
use std::string::StringBuf;

let s = StringBuf::from_slice("Hello");
defer s.free();
s.push(',');
s.extend_from_slice(" world");

println!("{}", s); // Hello, world
println!("{}", s.len()); // 12
```

## Work with characters

A character literal, such as `'a'`, is a byte (`u8`), so it is formatted as a number. Use `char()` to format it as a character:

```rust
use std::fmt::char;
use std::string::{is_digit, to_upper};

let c = "abc"[0];
println!("{}", c); // 97
println!("{}", c.char()); // a
println!("{}", c.to_upper().char()); // A
println!("{}", c.is_digit()); // false
println!("{}", '7' - '0'); // 7
```

For non-ASCII text, see [`std::string::unicode`](https://docs.alumina-lang.net/std/string/unicode).

## Format and join strings

```rust
use std::fmt::format;
use std::string::join;

let s = format!("{} is {}", "Ada", 36).unwrap();
defer s.free();
println!("{}", s); // Ada is 36

let list = ", ".join(&["a", "b", "c"][..].iter());
defer list.free();
println!("{}", list); // a, b, c
```

## Parse numbers

Use the `parse` function of the numeric type. It returns an `Option`, which is `none` if the string is not a valid number or if the value is out of range:

```rust
println!("{}", i32::parse("42").unwrap()); // 42
println!("{}", f64::parse("2.5").unwrap()); // 2.5
println!("{}", i64::parse_with_radix("ff", 16).unwrap()); // 255
println!("{}", u8::parse("300").is_none()); // true
println!("{}", u16::parse("http").unwrap_or(80)); // 80
```

`parse` requires the entire string to be a number. Use `parse_prefix` to parse a number at the beginning of a string. It returns the number and the rest of the string:

```rust
let (size, unit) = f64::parse_prefix("1.5em").unwrap();
println!("{} {}", size, unit); // 1.5 em
```

## Align, pad, and format values

Each `{}` placeholder in the format string is replaced with the next argument. To customize the formatting of an argument, use an adapter from [`std::fmt`](https://docs.alumina-lang.net/std/fmt):

```rust
use std::fmt::{center, debug, hex, pad_end, pad_with, precision, repeat, scientific, zero_pad};

println!("[{}]", 42.pad_with(6, ' ')); // [    42]
println!("[{}]", "tea".pad_end(6, ' ')); // [tea   ]
println!("[{}]", "tea".center(7, ' ')); // [  tea  ]
println!("[{}]", 42.zero_pad(6)); // [000042]
println!("[{}]", 255.hex()); // [ff]
println!("[{}]", 255.hex().uppercase().with_prefix()); // [0xFF]
println!("[{}]", 3.14159.precision(2)); // [3.14]
println!("[{}]", 1234.5.scientific()); // [1.2345e3]
println!("[{}]", "-".repeat(10)); // [----------]
println!("{}", (1, "a").debug()); // (1, "a")
println!("{{{}}}", 1); // {1}
```

- Widths are in bytes, so non-ASCII text is not aligned correctly.
- Use `{0}`, `{1}`, etc. to refer to an argument by its index.
- Use `.debug().pretty()` to print each field and element on a separate line.

# Input and output

## Read lines from standard input

```rust,no_run
use std::io::{BufferedReader, StdioStream, lines};

let stdin = StdioStream::stdin();
let reader = BufferedReader::new(&stdin, 4096);
defer reader.free();

let lines = reader.lines();
defer lines.free();
for line in lines {
    println!("[{}]", line.unwrap());
}
```

- Each line is only valid until the next line is read. Use `StringBuf::from_slice(line)` to make a copy.
- `std::io::lines` and `std::string::lines` have the same name. To use both in the same scope, import one of them and call the other with its full path, e.g. `std::string::lines(text)`.

## Prompt for input

Use `read_line` to read a single line:

```rust,no_run
use std::io::{BufferedReader, StdioStream, read_line};
use std::string::StringBuf;

let stdin = StdioStream::stdin();
let reader = BufferedReader::new(&stdin, 4096);
defer reader.free();
let name = StringBuf::new();
defer name.free();

print!("Your name? ");
if reader.read_line(&name).unwrap() { // false at the end of the input
    println!("Hello, {}!", name);
}
```

## Read and write files

```rust,no_run
use std::fs::{File, Path, exists, remove_file};
use std::fmt::writeln;
use std::io::{BufferedReader, lines};

let path = Path::new("squares.txt");

let file = File::create(path).unwrap();
for i in 1..=3 {
    writeln!(&file, "{} {}", i, i * i).unwrap();
}
file.close().unwrap();

// Read the entire file
let text = File::read_to_string(path).unwrap();
defer text.free();
println!("{}", text);

// Read the file line by line
let file = File::open(path).unwrap();
defer file.close();
let reader = BufferedReader::new(&file, 4096);
defer reader.free();
let lines = reader.lines();
defer lines.free();
for line in lines {
    println!("{}", line.unwrap());
}

if exists(path) {
    remove_file(path).unwrap();
}
```

- To append to an existing file, open it with `OpenOptions::new().append(true).create(true).open(path)`.
- `writeln!` to a file returns an [`io::Result`](https://docs.alumina-lang.net/std/io/Result.html). In functions that return an `io::Result`, use the `?` operator to propagate the error: `writeln!(&file, ...)?`.
- For many small writes, wrap the file in a [`BufferedWriter`](https://docs.alumina-lang.net/std/io/BufferedWriter.html), and call `flush()` at the end. `writeln!` to a `BufferedWriter` returns a `fmt::Result`, which must be converted to an `io::Result`: `writeln!(&writer, ...).map_err(Error::from_fmt)?`.

## List, create, and remove directories

```rust
use std::fs::{DirBuilder, FileAttr, FileType, Path, read_directory, remove_directory};

let path = Path::new("cookbook_example/nested");
DirBuilder::new().recursive(true).create(path).unwrap(); // like `mkdir -p`

let entries = read_directory(Path::new("cookbook_example")).unwrap();
defer entries.close();
for entry in entries {
    let entry = entry.unwrap();
    if entry.name() != "." && entry.name() != ".." {
        println!("{} {}", entry.name(), entry.file_type() == FileType::Directory); // nested true
    }
}

let attributes = FileAttr::from_path(path).unwrap();
println!("{} {}", attributes.size(), attributes.modified().total_secs());

remove_directory(path).unwrap(); // the directory must be empty
remove_directory(Path::new("cookbook_example")).unwrap();
```

## Read command line arguments

Declare a parameter of type `&[&[u8]]` in `main`. The first element is the name of the program:

```rust
fn main(args: &[&[u8]]) {
    for (i, arg) in args[1..].iter().enumerate() {
        println!("{}: {}", i, arg);
    }
}
```

# Collections

## Use a growable array

```rust
use std::cmp::{sort, sort_by_key};
use std::collections::Vector;
use std::fmt::debug;

let v: Vector<i32> = Vector::from_slice(&[3, 1, 2]);
defer v.free();
v.push(4);

v[..].sort();
println!("{} {}", v[0], v.len()); // 1 4
println!("{}", v[..].last().unwrap()); // 4

for x in v {
    println!("{}", x); // 1
}
for (i, x) in v.iter().enumerate() {
    println!("{}: {}", i, x); // 0: 1
}

// `iter()` returns copies of the elements. To modify the elements in place, use `iter_mut()`, which
// returns mutable pointers. `iter_ref()` returns const pointers.
for x in v.iter_mut() {
    *x *= 10;
}
println!("{}", v[..].debug()); // [10, 20, 30, 40]

v[..].sort_by_key(|x: &i32| -> i32 { -*x });
assert_eq!(v[0], 40);

// Remove a single element, a range, or all elements that do not satisfy a predicate.
v.remove(0); // `swap_remove` is faster, but does not preserve the order
v.drain(..1);
v.retain(|x: &i32| -> bool { *x > 10 });
println!("{}", v[..].debug()); // [20]
```

## Use a hash map or a hash set

```rust
use std::collections::{HashMap, HashSet};

let ages: HashMap<&[u8], i32> = HashMap::new();
defer ages.free();
ages.insert("Ada", 36);
ages.insert("Alan", 41);

let ada: &[u8] = "Ada";
println!("{}", ages.get(&ada).unwrap()); // 36
println!("{}", ages.contains(&ada)); // true

// The iteration order is unspecified.
for (name, age) in ages {
    println!("{} {}", name, age);
}

// Count occurrences. `get_or_insert` returns a pointer to the value, and inserts 0 if there is none.
let counts: HashMap<u8, i32> = HashMap::new();
defer counts.free();
for c in "banana" {
    *counts.get_or_insert(c, 0) += 1;
}
println!("{}", counts.get(&'a').unwrap()); // 3

let seen: HashSet<i32> = HashSet::new();
defer seen.free();
seen.insert(1);
println!("{}", seen.contains(&1)); // true
```

If the keys own memory, such as `StringBuf`, use `get_borrowed` to look up a value by a slice, and `free_all` to free the map together with its keys and values:

```rust
use std::collections::HashMap;
use std::string::StringBuf;

let map: HashMap<StringBuf, i32> = HashMap::new();
defer map.free_all();
map.insert(StringBuf::from_slice("one"), 1);
println!("{}", map.get_borrowed("one").unwrap()); // 1
```

## Use a sorted map

`BTreeMap` keeps its entries sorted by key, and supports range queries:

```rust
use std::collections::BTreeMap;

let events: BTreeMap<i32, &[u8]> = BTreeMap::new();
defer events.free();
events.insert(1969, "Moon landing");
events.insert(1903, "first flight");
events.insert(1957, "Sputnik");

// Entries are iterated in ascending order of the keys.
for (year, event) in events {
    println!("{} {}", year, event);
}

println!("{}", events.range(1950..1970).count()); // 2
println!("{}", events.range(..1950).next_back().unwrap().1); // first flight
println!("{}", events.pop_first().unwrap().0); // 1903
```

`BTreeSet` is the equivalent for sets. The keys of both collections must be comparable with `<`. See [Make a type comparable and hashable](#make-a-type-comparable-and-hashable) for custom types.

## Transform, filter, and search with iterators

Iterator adapters, such as `map` and `filter`, are lazy and do not allocate intermediate collections. The parameter and return types of anonymous functions are not inferred, and must be specified:

```rust
use std::collections::Vector;

let numbers = [1, 2, 3, 4, 5, 6];
let squares = numbers.iter()
    .filter(|x: i32| -> bool { x % 2 == 0 })
    .map(|x: i32| -> i32 { x * x });
let v: Vector<i32> = Vector::from_iter(&squares);
defer v.free();
assert_eq!(v[..], [4, 16, 36][..]);

let limit = 4;
println!("{}", numbers.iter().any(|=limit, x: i32| -> bool { x > limit })); // true
println!("{}", numbers.iter().find_index(|x: i32| -> bool { x == 3 }).unwrap()); // 2
```

`|=limit, ...|` captures the variable by value, and `|&limit, ...|` captures it by reference.

## Compute the union, intersection, and difference of sets

```rust
use std::collections::HashSet;

let a: HashSet<i32> = HashSet::from_iter(&(1..=4));
defer a.free();
let b: HashSet<i32> = HashSet::from_iter(&(3..=6));
defer b.free();

// Set operations return iterators, which can be collected into a new set.
let either: HashSet<i32> = HashSet::from_iter(&a.union(&b));
defer either.free();
println!("{}", either.len()); // 6

// 3 and 4 are in both sets, 1 and 2 are only in `a`.
println!("{}", a.intersection(&b).sum()); // 7
println!("{}", a.difference(&b).sum()); // 3
```

# Types

## Make a type comparable and hashable

Use mixins to implement `==` and hashing for a struct or an enum. Both are required for elements of a `HashSet` and keys of a `HashMap`:

```rust
use std::collections::HashSet;

struct Point { x: i32, y: i32 }

impl Point {
    use std::cmp::DefaultEquatable;
    use std::hash::{DefaultHashable, Hasher};

    mixin DefaultEquatable<Point>; // `==`, compares all fields
    mixin<H: Hasher<H>> DefaultHashable<Point, H>; // `hash`, for HashMap and HashSet
}

assert!(Point { x: 1, y: 2 } == Point { x: 1, y: 2 });

let points: HashSet<Point> = HashSet::new();
defer points.free();
points.insert(Point { x: 1, y: 2 });
```

To also support `<` and sorting, use [`LexicographicComparable`](https://docs.alumina-lang.net/std/cmp/LexicographicComparable.html) instead of `DefaultEquatable`. Structs are compared field by field in the order of declaration, and enums are compared by their underlying value.

## Make a type printable

Implement the `fmt` method. To print a value for debugging, use the [`debug()`](https://docs.alumina-lang.net/std/fmt/debug.html) adapter instead, which does not require an implementation.

```rust
struct Point { x: i32, y: i32 }

impl Point {
    use std::fmt::{Formatter, Result, write};

    fn fmt<F: Formatter<F>>(self: &Point, f: &mut F) -> Result {
        write!(f, "({}, {})", self.x, self.y)
    }
}

println!("{}", Point { x: 1, y: 2 }); // (1, 2)
```

## Define a tagged union

Enum members cannot carry data. Use a `union` for the data, and an `enum` for the tag:

```rust
enum ShapeKind { Circle, Rectangle }

union ShapeData {
    radius: f64,
    size: (f64, f64),
}

struct Shape { kind: ShapeKind, data: ShapeData }

impl Shape {
    fn circle(radius: f64) -> Shape {
        Shape { kind: ShapeKind::Circle, data: ShapeData { radius: radius } }
    }

    fn rectangle(width: f64, height: f64) -> Shape {
        Shape { kind: ShapeKind::Rectangle, data: ShapeData { size: (width, height) } }
    }

    fn area(self: &Shape) -> f64 {
        switch self.kind {
            ShapeKind::Circle => 3.14159 * self.data.radius * self.data.radius,
            ShapeKind::Rectangle => self.data.size.0 * self.data.size.1,
            _ => unreachable!(),
        }
    }
}

println!("{}", Shape::rectangle(2.0, 3.0).area()); // 6.0
```

If the set of types is not known in advance, use a protocol and [`dyn` pointers](./lang_guide.md#dyn-pointers) instead.

## Implement an iterator

Implement the `next` method to use a type in a `for` loop. The `Iterator` and `IteratorExt` mixins add the iterator adapters, such as `map` and `filter`:

```rust
struct Countdown { from: i32 }

impl Countdown {
    use std::iter::{Iterator, IteratorExt};

    fn next(self: &mut Countdown) -> Option<i32> {
        if self.from == 0 {
            return Option::none();
        }
        self.from -= 1;
        Option::some(self.from + 1)
    }

    mixin Iterator<Countdown, i32>;
    mixin IteratorExt<Countdown, i32>;
}

let countdown = Countdown { from: 3 };
for i in countdown {
    println!("{}", i); // 3
}
```

To use a collection in a `for` loop, implement the `iter` method, which returns an iterator. By convention, `iter_ref` returns an iterator over `&T`, and `iter_mut` returns an iterator over `&mut T`, which allows modifying the elements in place. If the elements are stored in a slice, return the iterator of the slice:

```rust
use std::iter::{DoubleEndedIterator, DoubleEndedIteratorExt, Iterator, IteratorExt};
use std::mem::SliceIterator;

struct Hand { cards: [i32; 5], count: usize }

impl Hand {
    fn iter(self: &Hand) -> SliceIterator<&i32> {
        self.cards[..self.count].iter()
    }
}

let hand = Hand { cards: [7, 2, 9, 0, 0], count: 3 };
for card in hand.iter().rev() {
    println!("{}", card); // 9
}
```

To support iteration in reverse order with `rev`, implement the `next_back` method, and add the `DoubleEndedIterator` and `DoubleEndedIteratorExt` mixins.

# Memory

## Allocate memory on the heap

Use `mem::alloc` to allocate a single value, and `slice::alloc` to allocate a slice. The memory is uninitialized, and must be freed explicitly:

```rust
use std::mem::{alloc, free, slice};

let x: &mut i32 = alloc();
defer free(x);
*x = 42;

let buf: &mut [u8] = slice::alloc(1024);
defer buf.free();
buf.fill(0);
```

## Implement a linked data structure

Pointers can be `null`, so the links between nodes can be plain `&mut Node` pointers. This example implements a binary search tree:

```rust
use std::mem::{alloc, free};

struct Node { value: i32, left: &mut Node, right: &mut Node }

fn insert(node: &mut Node, value: i32) -> &mut Node {
    if node == null {
        let node: &mut Node = alloc();
        *node = Node { value: value, left: null, right: null };
        return node;
    }
    if value < node.value {
        node.left = insert(node.left, value);
    } else {
        node.right = insert(node.right, value);
    }
    node
}

fn print(node: &Node) {
    if node != null {
        print(node.left);
        println!("{}", node.value);
        print(node.right);
    }
}

fn free_all(node: &mut Node) {
    if node != null {
        free_all(node.left);
        free_all(node.right);
        free(node);
    }
}

let tree: &mut Node = null;
for value in [2, 3, 1] {
    tree = insert(tree, value);
}
print(tree); // prints 1, 2 and 3
free_all(tree);
```

## Free a collection and its elements

`free()` only frees the memory of the collection itself. If the elements also own memory, use `free_all()` to free the elements as well:

```rust
use std::collections::Vector;
use std::string::StringBuf;

let names: Vector<StringBuf> = Vector::new();
defer names.free_all();
names.push(StringBuf::from_slice("Ada"));
names.push(StringBuf::from_slice("Alan"));
```

# Errors

## Return and handle errors

```rust
enum ParseError { Empty, NotANumber }

fn parse_age(text: &[u8]) -> Result<i32, ParseError> {
    if text.is_empty() {
        return Result::err(ParseError::Empty);
    }
    // `ok_or` converts an `Option` to a `Result`, with the given error if there is no value.
    let age = i32::parse(text).ok_or(ParseError::NotANumber)?;
    Result::ok(age)
}

let age = parse_age("x");
if age.is_err() {
    println!("wrong"); // wrong
}
println!("{}", parse_age("36").unwrap()); // 36
println!("{}", parse_age("").unwrap_or(0)); // 0
```

The `?` operator returns the error of a `Result` without converting it. If the enclosing function has a different error type, convert the error with `.map_err(...)` first.

## Return an error from `main`

If `main` returns an error, the program prints the error and exits with exit code 1.

```rust
use std::fs::{File, Path};
use std::io::Error;

fn main() -> Result<(), Error> {
    let text = File::read_to_string(Path::new("/etc/hosts"))?;
    defer text.free();
    println!("{}", text);
    Result::ok(())
}
```

# System

## Call a C function

Declare the function with `extern "C"`. Declarations for the C standard library are in the `libc` module. C strings must be null-terminated: use `c_str!` for string literals, and [`CString`](https://docs.alumina-lang.net/std/ffi/CString.html) to convert other strings to and from C strings.

```rust
use std::ffi::{CString, c_str};
use libc::{c_char, c_int, c_void};

extern "C" fn setenv(name: &c_char, value: &c_char, overwrite: c_int) -> c_int;

// Callback that is called from C
extern "C" fn compare(a: &c_void, b: &c_void) -> c_int {
    *(a as &i32) - *(b as &i32)
}

fn main() {
    let value = CString::from_slice("blue");
    defer value.free();
    setenv(c_str!("COLOR"), value.ptr, 1);
    println!("{}", CString::from_raw(libc::getenv(c_str!("COLOR")))); // blue

    let numbers = [3, 1, 2];
    libc::qsort(&numbers as &mut c_void, numbers.len(), 4, compare);
    println!("{}", numbers[0]); // 1
}
```

To link a library, use `--link-args`, e.g. `aluminac main.alu --link-args "-lsqlite3"`. See [foreign functions](./lang_guide.md#foreign-functions) in the language guide for more details, including how to call Alumina functions from C.

## Run another program

```rust
use std::fs::Path;
use std::process::{Command, Stdio};
use std::string::trim;

let child = Command::new(Path::new("echo"))
    .args(&["hello", "world"])
    .stdout(Stdio::Piped) // inherited from the current process by default
    .spawn()
    .unwrap();
let output = child.wait_with_output().unwrap();
defer output.free();
println!("{}", output.stdout[..].trim()); // hello world
println!("{}", output.status.success()); // true
```

To run a program and wait for it to exit without capturing the output, use `Command::new(...).args(...).status()`. The command is not interpreted by a shell. To use shell features, such as pipes and wildcards, run the shell explicitly: `Command::new(Path::new("sh")).args(&["-c", "ls *.txt | wc -l"])`.

## Read environment variables

```rust
use std::process::env;

let home = env().get("HOME").unwrap_or("/");
println!("{}", home);

for (name, value) in env() {
    println!("{}={}", name, value);
}
```

## Measure time and generate random numbers

```rust
use std::random::thread_rng;
use std::time::{Duration, Instant};

let start = Instant::now();
libc::usleep(1000);
assert!(start.elapsed() >= Duration::from_millis(1));

let dice = thread_rng().next(1..=6);
assert!(dice >= 1 && dice <= 6);

let cards = [1, 2, 3, 4];
thread_rng().shuffle(cards[..]);
```

## Write a TCP server

This server handles each connection in a separate thread:

```rust,no_run
use std::io::{Error, read_line};
use std::fmt::writeln;
use std::net::{SocketAddr, TcpListener, TcpStream, buffered};
use std::string::StringBuf;
use std::thread::spawn;

fn answer(socket: TcpStream) -> Result<(), Error> {
    defer socket.close();
    let (reader, writer) = socket.buffered(1024, 1024);
    defer reader.free();
    defer writer.free();

    let line = StringBuf::new();
    defer line.free();
    if reader.read_line(&line)? {
        writeln!(&writer, "You said: {}", line).map_err(Error::from_fmt)?;
        writer.flush()?;
    }
    Result::ok(())
}

fn main() -> Result<(), Error> {
    let listener = TcpListener::bind(&SocketAddr::parse("127.0.0.1:8080").unwrap())?;
    defer listener.close();
    loop {
        let (socket, _address) = listener.accept()?;
        spawn(|=socket| {
            let _ = answer(socket);
        }).detach();
    }
}
```

- **Threads:** compile the program with `--cfg threading`.
- **Client:** use `TcpStream::connect(&address)` to connect to a server.
- **Timeouts:** reads block until data is available. To set a timeout, use `socket.set_read_timeout(Option::some(Duration::from_secs(5)))`.
- **Name resolution:** use [`NameLookup::resolve("example.com", 80)`](https://docs.alumina-lang.net/std/net/NameLookup.html) to resolve a host name to a list of addresses.

# Threads

Programs that use threads must be compiled with `--cfg threading`.

## Run code in other threads

```rust
use std::thread::spawn;

let numbers = [1, 2, 3, 4];
let first = spawn(|&numbers| -> i32 { numbers[0] + numbers[1] });
let second = spawn(|&numbers| -> i32 { numbers[2] + numbers[3] });
println!("{}", first.join() + second.join()); // 10
```

- `join` waits for the thread to finish, and returns the return value of its function.
- Variables that are captured by reference must remain valid until the thread finishes.
- A panic in any thread terminates the entire program.

## Share data between threads

Use an `Atomic` for a single value, and a `Mutex` to protect other shared data:

```rust
use std::collections::Vector;
use std::sync::{Atomic, Mutex, Ordering};
use std::thread::{JoinHandle, spawn};

let done: Atomic<i32> = Atomic::new(0);
let mutex = Mutex::new();
let results: Vector<i32> = Vector::new();
defer results.free();

let threads: Vector<JoinHandle<()>> = Vector::new();
defer threads.free();
for i in 0..4 {
    threads.push(spawn(|=i, &done, &mutex, &results| {
        done.fetch_add(1, Ordering::Relaxed);

        // Only one thread at a time can hold the mutex.
        mutex.lock();
        defer mutex.unlock();
        results.push(i * i);
    }));
}
for thread in threads.iter_mut() {
    thread.join();
}
println!("{} {}", done.load(Ordering::Relaxed), results.len()); // 4 4
```

## Initialize a static lazily

```rust
use std::collections::HashMap;
use std::sync::Lazy;

static planets: Lazy<HashMap<&[u8], i32>> = Lazy::new(|| -> HashMap<&[u8], i32> {
    let map: HashMap<&[u8], i32> = HashMap::new();
    map.insert("Earth", 3);
    map.insert("Mars", 4);
    map
});

println!("{}", planets.get_ref().get(&"Mars").unwrap()); // 4
```

The value is initialized by the first thread that accesses it. Other threads that access it during the initialization wait until it is complete. `Lazy` can also be used without `--cfg threading`.

## Send values between threads

```rust
use std::sync::channel::Channel;
use std::thread::spawn;

let channel: Channel<i32> = Channel::new(16);
defer channel.free();

let sender = spawn(|&channel| {
    for i in 1..=3 {
        channel.send(i * i).unwrap();
    }
    channel.close();
});
defer sender.join();

for value in channel {
    println!("{}", value); // 1
}
```

## Limit concurrency

Use a `Semaphore` to limit the number of threads that can execute a section of code at the same time:

```rust
use std::sync::Semaphore;
use std::thread::{JoinHandle, spawn};

let downloads = Semaphore::new(2);
let threads: [JoinHandle<()>; 5];
for i in 0usize..5 {
    threads[i] = spawn(|&downloads| {
        downloads.acquire(); // blocks while two other threads hold a permit
        defer downloads.release();
        // ...
    });
}
for thread in threads {
    thread.join();
}
```

See [`std::sync`](https://docs.alumina-lang.net/std/sync) for other synchronization primitives, such as `Barrier`, which makes a group of threads wait for each other, and `WaitGroup`, which waits for a number of tasks to complete.

## Use a thread pool

Use a `ThreadPool` to run many small tasks on a fixed number of threads:

```rust
use std::thread::pool::ThreadPool;

let pool = ThreadPool::unbounded(4);
let task = pool.spawn(|| -> i32 { 6 * 7 }).unwrap();
println!("{}", task.wait()); // 42

let numbers = [1, 2, 3, 4];
let squares: [i32; 4];
for i in 0usize..numbers.len() {
    pool.spawn_detached(|=i, &numbers, &squares| {
        squares[i] = numbers[i] * numbers[i];
    }).unwrap();
}
pool.join(); // closes the pool and waits for all tasks to complete
println!("{}", squares[3]); // 16
```
