# Contributing to Alumina

Issues, pull requests, and feature requests are most welcome. Before you start a large change, open an issue to discuss it.

## Reporting a bug

Include the following information:

- a minimal program that reproduces the bug
- the command line
- the expected and the actual behavior
- the output of `aluminac --version`
- if you have `alumina-boot`, whether it has the same bug

## Setting up

1. Install the [prerequisites](./README.md#prerequisites).
2. Build the compiler:

   ```bash
   make
   ```

This downloads a release of `aluminac`, compiles the source code with it, and creates the symbolic link `./aluminac`. Subsequent builds are incremental. Changes to the standard library do not require a rebuild, as `./aluminac` uses the sources in [`sysroot`](./sysroot).

For an overview of the architecture and for debugging tips, see [docs/internals](./docs/internals).

## Testing

`make test-std` and `make test-lang` take a few seconds, `make test` takes a few minutes, and `make check` runs all checks of `aluminac`, the standard library, and the tools. CI also runs `make check-boot`, which checks that `alumina-boot` still works and requires Rust. For the complete list of test suites and for running individual tests, see [Tests](./docs/internals/README.md#tests).

Every change should include a test that fails without it:

| Change | Test |
| --- | --- |
| Standard library | A `#[test]` function in the same file, and an example in the documentation |
| Language (both compilers) | `tests/lang` |
| `aluminac` only, or programs that must not compile | A file in `tests/aluminac` |
| Errors and warnings | `tests/diag`, or `tests/aluminac/hints.txt` for hints |
| Command line options | `tests/aluminac/driver.sh` |
| Documentation | None. `rust` code blocks in `docs` and in the library documentation are compiled and run |

## Conventions

- **Bootstrapping:** the source code of `aluminac`, and the parts of the standard library that it uses, must compile with both compilers, and with the release of `aluminac` specified by `STAGE0_VERSION` in the [Makefile](./Makefile). `make` verifies this for the release, and `make check-boot` for `alumina-boot`.
- **Compiler-specific code:** use `#[cfg(boot)]` or `#[cfg(not(boot))]`, and only where it is unavoidable.
- **Platforms:** `aluminac` supports Linux (x86_64 and aarch64) and macOS (arm64). C types and constants differ between platforms. Use the definitions in [`sysroot/libc`](./sysroot/libc).
- **Naming:** as in Rust, use `PascalCase` for types, `snake_case` for functions and variables, and `UPPER_CASE` for constants.
- **Formatting:** indent with four spaces.
- **Style:** use the standard library where possible, and prefer iterators to counting loops.
- **Comments:** explain why the code does something, not what it does.
- **Changelog:** add user-visible changes to [CHANGELOG.md](./CHANGELOG.md).

## Ideas

[MISSING.md](./MISSING.md) lists known bugs and missing features. The standard library is a good place to start, e.g. with algorithms and collections, documentation and examples, or support for another platform.
