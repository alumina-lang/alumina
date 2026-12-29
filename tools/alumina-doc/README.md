# alumina-doc

`alumina-doc` generates a static documentation website for Alumina libraries from doc comments in the source code, and extracts the code examples into unit tests. The standard library documentation at <https://docs.alumina-lang.net> is generated with it.

## Usage

To generate the documentation of the standard library, run the following command in the root of the repository:

```bash
make docs
```

This writes the website to `build/debug/html` and the doctests to `build/debug/doctest.alu`. Use `make test-docs` to run the doctests.

To generate documentation for another library, run `alumina-doc` directly:

```bash
alumina-doc --output <directory> [options] <module>=<file>...
```

| Option | Description |
|---|---|
| `--output <directory>` | Output directory. The website is written to `html/`, and the doctests to `doctest.alu`. |
| `--base-url <url>` | Base URL of the published website, used for canonical links |
| `--source-url <url>` | Base URL for links to source files. The default is the `master` branch of the Alumina repository. |
| `--playground-url <url>` | URL of the playground, used for links to run the examples |

- **Static files:** copy the [`static`](./static) directory to `<directory>/html/static`. `make docs` does this automatically.
- **Hosting:** links between pages are absolute paths, so the website must be served from the root of a domain.
- **Errors:** if there are any errors, such as unresolved links, `alumina-doc` reports all of them and does not write any output.

## Writing doc comments

Use `///` to document the item that follows, and `//!` to document the enclosing module. The first paragraph is also used as the summary in listings and search results.

```rust
/// Returns the first element, or `none` if the slice is empty.
///
/// See also [last] and [std::option::Option].
///
/// ## Example
/// ```
/// assert_eq!([1, 2][..].first(), Option::some(1));
/// ```
```

Doc comments are written in Markdown. Paragraphs, headings, lists, tables, block quotes, fenced code blocks, inline code, emphasis, links, and images are supported. HTML is not supported and is displayed as text.

- **Links to items:** use `[path]`, or `[text](path)` for a custom link text. Paths are resolved in the scope of the documented item, so imported names do not need their full path. Links to fields and mixed-in methods are supported.
- **Literal brackets:** text in brackets that is not a valid path, such as `[a-z]`, is not a link. Otherwise, escape the bracket as `\[`.
- **Shared documentation:** use `/// @ path` to reuse the documentation of another item.
- **Titles:** use `#! Title` for a top-level heading. `#` headings are one level below it.

### Code examples

Code blocks are compiled and run as unit tests by default. To change this, specify one of the following types after the opening ` ``` `:

| Type | Compiled | Run | Description |
|---|---|---|---|
| none | yes | yes | Test that must succeed |
| `panics` | yes | yes | Test that must panic |
| `dubious` | yes | yes | Test that must succeed, but demonstrates error-prone code |
| `no_run` | yes | no | Code that cannot be run in a test, e.g. an infinite loop |
| `nasaldemons` | yes | no | Code with undefined behavior |
| `compile_fail` | no | no | Code that does not compile. This is not verified. |
| `no_test` | no | no | Code that cannot be tested |
| `bare` | no | no | Complete program with a `main` function |
| `pseudo_alumina` | no | no | Pseudocode with syntax highlighting |
| `not_alumina` | no | no | Anything other than Alumina code, without syntax highlighting |

### Attributes

| Attribute | Effect |
|---|---|
| `#[docs(hide)]` | Excludes the item and its members from the documentation. Items with a name that starts with `_` are also excluded. |
| `#[docs(no_index)]` | Generates the documentation of the item, but excludes it from listings and search. |
| `#[docs(builtin)]` | Marks a declaration as the documentation of a builtin type. |

### Re-exports

If a module imports an item from a nested module, the item is documented as a re-export. Imports from other modules are not shown, except in `std::prelude`.

If a module star-imports a nested module, e.g. `use bindings::*;` in `libc`, its page has a link to the nested module instead of a copy of each item. Search results show the shorter path, e.g. `libc::memcpy` instead of `libc::bindings::memcpy`, unless the name is shadowed in the importing module.

## Implementation

The frontend of `aluminac` parses the source files and resolves names. See the module documentation in [`main.alu`](./main.alu) for an overview of the pipeline. Items are documented for all platforms: variants of an item with different `#[cfg(...)]` attributes are documented separately, and each shows its conditions.

## Tests

Run `make test-alumina-doc` to run all tests of `alumina-doc`:

- **Unit tests** are in the source files.
- **Golden tests** are in [`tests/alumina-doc`](../../tests/alumina-doc). They compare the generated pages and errors with the expected output. To update the expected output after an intended change, run `python3 tests/alumina-doc/run.py --update build/debug/alumina-doc`, and review the diff.
