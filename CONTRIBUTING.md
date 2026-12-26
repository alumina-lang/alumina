# Contributing to Alumina

Issues, pull requests and feature requests are most welcome. If you want to change something large, open an issue first, so that no work is in vain.

## Reporting a bug

A small program, the command and what it did instead of what you expected is all that is needed, with the output of `aluminac --version`. If you have `alumina-boot` too, it helps to know whether it behaves the same.

## Setting up

[Building from source](./README.md#building-from-source) lists what to install. Then:

```bash
make
```

builds `alumina-boot` (written in Rust), and with it `aluminac` (written in Alumina), and leaves a link `./aluminac` to it. After a change, `make` builds only what is needed. If only the standard library changed, there is nothing to build: `./aluminac` uses the one in [`sysroot`](./sysroot).

[docs/internals](./docs/internals) explains how `aluminac` works and where to look when something is wrong.

## Testing

`make test-std` and `make test-lang` take seconds, `make test` a few minutes. [This table](./docs/internals/README.md#tests) lists all of them, and how to run only some. `make check` runs what CI does.

A change should come with a test that fails without it:

| Change | Test |
| --- | --- |
| Standard library | a `#[test]` function next to it, and an example in the documentation |
| Language, both compilers | `tests/lang` |
| `aluminac` only, or a program that must not compile | a file in `tests/aluminac` |
| Errors and warnings | `tests/diag`; `tests/aluminac/hints.txt` for hints |
| Command line | `tests/aluminac/driver.sh` |
| Documentation | code blocks marked `rust` in `docs`, and those in the library's documentation, are compiled and run |

## Things to know

- `aluminac` is built from nothing by `alumina-boot`, so its source, and the standard library that it uses, must compile with both. `make` and `make test-boot-std` find out.
- Code for only one of the compilers is marked with `#[cfg(boot)]` or `#[cfg(not(boot))]`. There should be little of it.
- `aluminac`'s platforms are Linux (x86_64 and aarch64) and macOS (arm64). C types and constants differ between them: they are in [`sysroot/libc`](./sysroot/libc).
- Naming is as in Rust: `PascalCase` for types, `snake_case` for functions and variables, `UPPER_CASE` for constants. Indent with four spaces.
- Prefer what the standard library has to writing it again, and iterators to counting loops.
- Comments say why, not what.
- User-visible changes get a line in [CHANGELOG.md](./CHANGELOG.md).

## Ideas

[MISSING.md](./MISSING.md) lists known bugs and missing features. The standard library is a good place to start: algorithms and collections, more documentation and examples, or a port to another platform.
