# How do I...? <!-- omit from toc -->

Short answers to what comes up in most programs. Each example can be pasted into the `main` function of a file. [Getting started](./getting_started.md) has a whole program, the [language guide](./lang_guide.md) explains the language, and [docs.alumina-lang.net](https://docs.alumina-lang.net) documents the standard library.

- [Text](#text)
- [Input and output](#input-and-output)
- [Collections](#collections)
- [Types](#types)
- [Memory](#memory)
- [Errors](#errors)
- [The rest of the system](#the-rest-of-the-system)
- [Threads](#threads)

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

`parse` needs the whole string to be a number. `parse_prefix` takes the one that it begins with, and returns the rest too:

```rust
let (size, unit) = f64::parse_prefix("1.5em").unwrap();
println!("{} {}", size, unit); // 1.5 em
```

## Align, pad and format numbers

Each `{}` is replaced with the next value (`{0}` with the first one). How a value is written is decided by a function on it, from [`std::fmt`](https://docs.alumina-lang.net/std/fmt):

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

The lengths are in bytes, so text with other characters than ASCII is not aligned this way. `.debug().pretty()` writes each field and element on its own line.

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

To add to the end of a file, open it with `OpenOptions::new().append(true).create(true).open(path)`.

Writing to a file returns an [`io::Result`](https://docs.alumina-lang.net/std/io/Result.html), so functions that return one can use `writeln!(&file, ...)?`. To write a lot, write to a [`BufferedWriter`](https://docs.alumina-lang.net/std/io/BufferedWriter.html) around the file, and `flush()` it at the end. (To that, it is a `fmt::Result`: `writeln!(&writer, ...).map_err(Error::from_fmt)?`.)

## List, create and remove directories

```rust
use std::fs::{DirBuilder, FileAttr, FileType, Path, read_directory, remove_directory};

let path = Path::new("cookbook_example/nested");
DirBuilder::new().recursive(true).create(path).unwrap(); // (like `mkdir -p`)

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

remove_directory(path).unwrap(); // (It has to be empty.)
remove_directory(Path::new("cookbook_example")).unwrap();
```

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

// Remove one element, some of them, or those that do not fulfill a condition.
v.remove(0); // `swap_remove` is faster, and does not keep the order
v.drain(..1);
v.retain(|x: &i32| -> bool { *x > 10 });
println!("{}", v[..].debug()); // [20]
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

## Keep things sorted, and find what is in a range

```rust
use std::collections::BTreeMap;

let events: BTreeMap<i32, &[u8]> = BTreeMap::new();
defer events.free();
events.insert(1969, "Moon landing");
events.insert(1903, "first flight");
events.insert(1957, "Sputnik");

// Always in the order of the keys, however they were inserted.
for (year, event) in events {
    println!("{} {}", year, event);
}

println!("{}", events.range(1950..1970).count()); // 2
println!("{}", events.range(..1950).next_back().unwrap().1); // first flight
println!("{}", events.pop_first().unwrap().0); // 1903
```

`BTreeSet` is the same without values. Both need keys that can be compared with `<`, see [below](#compare-my-own-type-with--or-use-it-as-a-key).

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

## Combine two sets

```rust
use std::collections::HashSet;

let a: HashSet<i32> = HashSet::from_iter(&(1..=4));
defer a.free();
let b: HashSet<i32> = HashSet::from_iter(&(3..=6));
defer b.free();

// These are iterators, which can be made into sets.
let either: HashSet<i32> = HashSet::from_iter(&a.union(&b));
defer either.free();
println!("{}", either.len()); // 6

// (3 and 4 are in both, 1 and 2 only in `a`.)
println!("{}", a.intersection(&b).sum()); // 7
println!("{}", a.difference(&b).sum()); // 3
```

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

A collection has a method `iter` that returns such an iterator. By convention, `iter_ref` returns one over `&T` and `iter_mut` one over `&mut T`, to change the elements in place. If what a collection contains is in a slice, that one's iterators do:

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

An iterator that can also go backwards has a method `next_back`, and `mixin DoubleEndedIterator<...>;` and `mixin DoubleEndedIteratorExt<...>;` for `rev`.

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

# The rest of the system

## Call a C function

Declare it with `extern "C"`. The C library's functions and types are in the module `libc` already. Text has to end with a zero byte for C: `c_str!` makes that of a constant, [`CString`](https://docs.alumina-lang.net/std/ffi/CString.html) of anything else (and gives C's strings to Alumina).

```rust
use std::ffi::{CString, c_str};
use libc::{c_char, c_int, c_void};

extern "C" fn setenv(name: &c_char, value: &c_char, overwrite: c_int) -> c_int;

// A function that C can call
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

If it is in another library, the linker has to know: `aluminac main.alu --link-args "-lsqlite3"`. The [language guide](./lang_guide.md#foreign-functions) has the rest, such as calling Alumina from C.

## Run another program

```rust
use std::fs::Path;
use std::process::{Command, Stdio};
use std::string::trim;

let child = Command::new(Path::new("echo"))
    .args(&["hello", "world"])
    .stdout(Stdio::Piped) // (Without this, it goes where that of this program goes.)
    .spawn()
    .unwrap();
let output = child.wait_with_output().unwrap();
defer output.free();
println!("{}", output.stdout[..].trim()); // hello world
println!("{}", output.status.success()); // true
```

`Command::new(...).args(...).status()` only runs it and waits. Anything with pipes or `*` in it is for a shell: `Command::new(Path::new("sh")).args(&["-c", "ls *.txt | wc -l"])`.

## Read environment variables

```rust
use std::process::env;

let home = env().get("HOME").unwrap_or("/");
println!("{}", home);

for (name, value) in env() {
    println!("{}={}", name, value);
}
```

## Measure time, wait, and pick random numbers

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

## Talk over the network

A server, which answers each connection in a thread of its own:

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

`TcpStream::connect(&address)` is the other side. Reading waits until something arrives, or as long as `socket.set_read_timeout(Option::some(Duration::from_secs(5)))` says. [`NameLookup::resolve("example.com", 80)`](https://docs.alumina-lang.net/std/net/NameLookup.html) has the addresses of a name.

# Threads

Programs with threads are compiled with `--cfg threading`.

## Do something in other threads

```rust
use std::thread::spawn;

let numbers = [1, 2, 3, 4];
let first = spawn(|&numbers| -> i32 { numbers[0] + numbers[1] });
let second = spawn(|&numbers| -> i32 { numbers[2] + numbers[3] });
println!("{}", first.join() + second.join()); // 10
```

`join` waits for the thread, and has what its function returned. The variables that a thread uses have to be there until then. A panic in a thread ends the whole program, as one in `main` does.

## Change something from several threads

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

        // Only one of them at a time from here on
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

## Initialize something when it is first needed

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

The first thread that needs it makes it, and others that come meanwhile wait. This works without `--cfg threading` too.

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

## Limit how many threads do something at a time

```rust
use std::sync::Semaphore;
use std::thread::{JoinHandle, spawn};

let downloads = Semaphore::new(2);
let threads: [JoinHandle<()>; 5];
for i in 0usize..5 {
    threads[i] = spawn(|&downloads| {
        downloads.acquire(); // Waits if two others are here
        defer downloads.release();
        // ...
    });
}
for thread in threads {
    thread.join();
}
```

`Barrier` lets threads wait for each other, and `WaitGroup` waits until a number of tasks are done. They are in [`std::sync`](https://docs.alumina-lang.net/std/sync), as is `Mutex`.

## Spread many small tasks over a few threads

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
pool.join(); // (Waits for all of them.)
println!("{}", squares[3]); // 16
```
