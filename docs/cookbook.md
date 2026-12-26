# How do I...? <!-- omit from toc -->

Short answers to what comes up in most programs. Each example can be pasted into the `main` function of a file. [Getting started](./getting_started.md) has a whole program, the [language guide](./lang_guide.md) explains the language, and [docs.alumina-lang.net](https://docs.alumina-lang.net) documents the standard library.

- [Text](#text)
- [Input and output](#input-and-output)
- [Collections](#collections)
- [Types](#types)
- [Memory](#memory)
- [Errors](#errors)

# Text

## Work with strings

A string is a slice of bytes, `&[u8]`. The functions for them are in [`std::string`](https://docs.alumina-lang.net/std/string), and are called like methods where they are imported:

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

What makes a new string returns a [`StringBuf`](https://docs.alumina-lang.net/std/string/StringBuf.html), which owns its memory and can grow. `s[..]` is the slice of all of it, which the functions above take, and which can be compared with other strings.

```rust
use std::string::StringBuf;

let s = StringBuf::from_slice("Hello");
defer s.free();
s.push(',');
s.extend_from_slice(" world");

println!("{}", s); // Hello, world
println!("{}", s.len()); // 12
```

## Work with single characters

`'a'` is a byte, a `u8`, and is printed as the number that it is. To print the character, use `char()`:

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

For text beyond ASCII, see [`std::string::unicode`](https://docs.alumina-lang.net/std/string/unicode).

## Put strings together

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

The number types have a function `parse`. The result is an `Option`, which has no value if the string is not a number of that type:

```rust
println!("{}", i32::parse("42").unwrap()); // 42
println!("{}", f64::parse("2.5").unwrap()); // 2.5
println!("{}", i64::parse_with_radix("ff", 16).unwrap()); // 255
println!("{}", u8::parse("300").is_none()); // true
println!("{}", u16::parse("http").unwrap_or(80)); // 80
```

## Align, pad and format numbers

Each `{}` is replaced with the next value (`{0}` with the first one). How a value is written is decided by a function on it, from [`std::fmt`](https://docs.alumina-lang.net/std/fmt):

```rust
use std::fmt::{debug, hex, pad_end, pad_with, precision, repeat, zero_pad};

println!("[{}]", 42.pad_with(6, ' ')); // [    42]
println!("[{}]", "tea".pad_end(6, ' ')); // [tea   ]
println!("[{}]", 42.zero_pad(6)); // [000042]
println!("[{}]", 255.hex()); // [ff]
println!("[{}]", 3.14159.precision(2)); // [3.14]
println!("[{}]", "-".repeat(10)); // [----------]
println!("{}", (1, "a").debug()); // (1, "a")
println!("{{{}}}", 1); // {1}
```

# Input and output

## Read lines from the standard input

(`lines` is also a function for strings, in `std::string`. Import only the one that is used, or call the other one as `std::string::lines(text)`.)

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

Each line is only there until the next one is read. To keep it, copy it (`StringBuf::from_slice(line)`).

To ask for something, read a single line:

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

// All of it at once
let text = File::read_to_string(path).unwrap();
defer text.free();
println!("{}", text);

// Line by line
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

Writing to a file returns an [`io::Result`](https://docs.alumina-lang.net/std/io/Result.html), so functions that return one can use `writeln!(&file, ...)?`. To write a lot, write to a [`BufferedWriter`](https://docs.alumina-lang.net/std/io/BufferedWriter.html) around the file, and `flush()` it at the end.

## Use the command line's arguments

`main` can have a parameter for them. The first one is the program itself:

```rust
fn main(args: &[&[u8]]) {
    for (i, arg) in args[1..].iter().enumerate() {
        println!("{}: {}", i, arg);
    }
}
```

# Collections

## Use a list that can grow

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

// To change the elements, iterate over pointers to them. (`iter_ref()` gives pointers to elements
// that are only read: `x` above is a copy.)
for x in v.iter_mut() {
    *x *= 10;
}
println!("{}", v[..].debug()); // [10, 20, 30, 40]

v[..].sort_by_key(|x: &i32| -> i32 { -*x });
assert_eq!(v[0], 40);
```

## Use a map or a set

```rust
use std::collections::{HashMap, HashSet};

let ages: HashMap<&[u8], i32> = HashMap::new();
defer ages.free();
ages.insert("Ada", 36);
ages.insert("Alan", 41);

let ada: &[u8] = "Ada";
println!("{}", ages.get(&ada).unwrap()); // 36
println!("{}", ages.contains(&ada)); // true

// (In no particular order)
for (name, age) in ages {
    println!("{} {}", name, age);
}

// Count something: a pointer to the value, which is 0 at first.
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

A map with keys that own their memory can be asked with a slice, and frees them with `free_all`:

```rust
use std::collections::HashMap;
use std::string::StringBuf;

let map: HashMap<StringBuf, i32> = HashMap::new();
defer map.free_all();
map.insert(StringBuf::from_slice("one"), 1);
println!("{}", map.get_borrowed("one").unwrap()); // 1
```

## Transform, filter and search

Iterators do it one element at a time, without intermediate lists. The types of the function's parameter and result are always written:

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

`|=limit, ...|` uses the value of a variable around the function, `|&limit, ...|` refers to the variable itself.

# Types

## Compare my own type with `==`, or use it as a key

```rust
use std::collections::HashSet;

struct Point { x: i32, y: i32 }

impl Point {
    use std::cmp::DefaultEquatable;
    use std::hash::{DefaultHashable, Hasher};

    mixin DefaultEquatable<Point>; // ==, by all of the fields
    mixin<H: Hasher<H>> DefaultHashable<Point, H>; // for HashMap and HashSet
}

assert!(Point { x: 1, y: 2 } == Point { x: 1, y: 2 });

let points: HashSet<Point> = HashSet::new();
defer points.free();
points.insert(Point { x: 1, y: 2 });
```

It is the same for an `enum`. To compare with `<`, and to sort, use [`LexicographicComparable`](https://docs.alumina-lang.net/std/cmp/LexicographicComparable.html) instead of `DefaultEquatable`: it compares the fields from the first to the last, or the values of an enum.

## Print my own type

Give it a method `fmt`. For a quick look at any value, use [`debug()`](https://docs.alumina-lang.net/std/fmt/debug.html).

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

## Have a value that is one of several types

There is no `enum` with data. A `union` has the values and an `enum` tells which one it is:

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

If the types are open-ended, use a protocol and [`dyn` pointers](./lang_guide.md#dyn-pointers).

## Make my own type work with `for`

Give it a method `next`. With the two mixins it also has the methods of iterators (`map`, `filter`, ...):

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

A collection has a method `iter` that returns such an iterator.

# Memory

## Allocate something

`mem::alloc` allocates one value, `slice::alloc` several. Neither initializes them. Everything is freed by hand:

```rust
use std::mem::{alloc, free, slice};

let x: &mut i32 = alloc();
defer free(x);
*x = 42;

let buf: &mut [u8] = slice::alloc(1024);
defer buf.free();
buf.fill(0);
```

## Make a linked structure

A pointer can be `null`, so the type of the links is simply `&mut Node`:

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

## Free what a collection contains

`free()` of a collection only frees its own memory. If the elements own some as well, `free_all()` frees those too:

```rust
use std::collections::Vector;
use std::string::StringBuf;

let names: Vector<StringBuf> = Vector::new();
defer names.free_all();
names.push(StringBuf::from_slice("Ada"));
names.push(StringBuf::from_slice("Alan"));
```

# Errors

## Return an error, and handle one

```rust
enum ParseError { Empty, NotANumber }

fn parse_age(text: &[u8]) -> Result<i32, ParseError> {
    if text.is_empty() {
        return Result::err(ParseError::Empty);
    }
    // (An `Option` becomes a `Result` with the error to have if it is empty.)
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

`?` returns the error of a `Result` as it is. Where the function has another type of error, convert it with `.map_err(...)` before.

## Return an error from `main`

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

If it is an error, the program prints it and exits with 1.
