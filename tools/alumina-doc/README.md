# alumina-doc

The generator of the documentation of Alumina libraries, such as <https://docs.alumina-lang.net>. From the comments in the source code, it writes a website and a file with the examples as tests.

```bash
make docs              # build/debug/html and build/debug/doctest.alu
make test-docs         # run the examples of the standard library
make test-alumina-doc  # the tests of alumina-doc itself
```

For other libraries:

```bash
alumina-doc --output <directory> [options] <module>=<file>...
```

The pages are in `<directory>/html`, to which [`static`](./static) has to be copied, and their links are for the root of a website. See `--help` for the options. If there are errors, nothing is written.

## Writing documentation

`///` before an item is its documentation, and `//!` is that of the module it is in. The first paragraph is also shown in lists and search results.

```rust
/// Returns the first element, or none if the slice is empty.
///
/// See also [last] and [std::option::Option].
///
/// ## Example
/// ```
/// assert_eq!([1, 2][..].first(), Option::some(1));
/// ```
```

It is Markdown, with paragraphs, headings, lists, tables, quotes, code, emphasis, links and images. There is no HTML.

- `[path]` is a link to an item, and `[text](path)` too. Names are looked up as in the code there, so what is imported does not need its whole path. Fields and methods that are mixed in can also be linked to. Other text in brackets, such as `[a-z]`, is only text, and `\[` is always a bracket.
- `/// @ path` stands for the documentation of another item.
- `#! Title` is a title.

An example is a test, unless there is one of these words after the ` ``` `:

| Word | Compiled | Run | |
|---|---|---|---|
| (none) | yes | yes | |
| `panics` | yes | yes | It has to panic. |
| `dubious` | yes | yes | Something to be careful with |
| `no_run` | yes | no | |
| `nasaldemons` | yes | no | Undefined behavior |
| `compile_fail` | no | no | It does not compile. |
| `no_test` | no | no | |
| `bare` | no | no | A whole program, with its `main` function |
| `pseudo_alumina` | no | no | Not a program |
| `not_alumina` | no | no | Something else, without colors |

These attributes are for the documentation:

- `#[docs(hide)]`: it is not a part of it, and neither is what is in it. The same goes for names that start with `_`.
- `#[docs(no_index)]`: it has a page, but is not listed anywhere.
- `#[docs(builtin)]`: it stands for a builtin type.

An item that a module imports from a module inside of it is shown as a re-export.

## How it works

The front end of `aluminac` parses the files and resolves the names; [`main.alu`](./main.alu) says what the modules do. All variants of what is different for other platforms (`#[cfg(...)]`) are in the documentation, with a page each.

The tests are unit tests in the source, and the pages and errors of the files in [`tests/alumina-doc`](../../tests/alumina-doc) (`run.py --update` writes them anew).
