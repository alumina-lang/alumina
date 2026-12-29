# How aluminac works

This document is an overview of the architecture of `aluminac` for contributors. See also the [development log](./development_log.md), which records findings, design decisions, and open issues, and the [idiom backlog](./idiom_backlog.md), a list of code in the compiler that could be more idiomatic.

## Two compilers

[`alumina-boot`](../../src/alumina-boot) is the original compiler, written in Rust, and generates C. [`aluminac`](../../src/aluminac) is the self-hosted compiler and generates native code with LLVM 22. Releases contain only `aluminac`. The two compilers share the Tree-sitter grammar ([`common/grammar.js`](../../common/grammar.js)) and the standard library ([`sysroot`](../../sysroot)).

By default, `aluminac` is bootstrapped with `alumina-boot`. This has the following consequences:

- The source code of `aluminac`, and the parts of the standard library that it uses, must compile with `alumina-boot`. `make` verifies this, unless `STAGE0` is set.
- `alumina-boot` is the reference implementation of the language. Unintentional differences in behavior are bugs in `aluminac`. `aluminac` may accept programs that `alumina-boot` rejects, e.g. because it infers more types, if the meaning of the program is unambiguous.
- Code that is specific to `alumina-boot` is marked with `#[cfg(boot)]`. It is mostly limited to primitives that differ between C and LLVM.

The build has three stages: `alumina-boot` compiles `aluminac` to stage 1 through C, stage 1 compiles stage 2 (`build/debug/aluminac`), and stage 2 compiles stage 3. Stage 3 is only built by `make bootstrap`, which verifies that stages 2 and 3 have identical LLVM IR.

### Bootstrapping without alumina-boot

An existing `aluminac` can compile stage 1 instead of `alumina-boot`. In this case, Rust is not required:

```bash
make stage0
make STAGE0=build/stage0/bin/aluminac
```

`make stage0` installs the release specified by `STAGE0_VERSION` in the [Makefile](../../Makefile). CI verifies that this release can compile the current source code, so that `alumina-boot` can be removed in the future. Until then, the source code must compile with both.

To bootstrap `aluminac` on a platform without a release, compile it to an object file on another platform. LLVM for the new platform is only required for linking:

```bash
# On an existing platform
make stage0-object TARGET=aarch64-unknown-linux-gnu

# On the new platform, after copying build/stage0/aluminac-aarch64-unknown-linux-gnu.o
make build/stage0/linked STAGE0_OBJECT=aluminac-aarch64-unknown-linux-gnu.o
make STAGE0=build/stage0/linked
```

## From source to program

All source files of a program are compiled together with the standard library. `Compiler::compile` in [`main.alu`](../../src/aluminac/main.alu) runs the following steps:

1. **Parsing** ([`frontend.alu`](../../src/aluminac/frontend.alu), [`parser/`](../../src/aluminac/parser)). Tree-sitter parses each file into a syntax tree. *Pass 1* registers all items in scopes ([`scope.alu`](../../src/aluminac/scope.alu)). *Pass 2* creates the AST ([`ast.alu`](../../src/aluminac/ast.alu)), resolves names, and expands macros (`parser/expr.alu`). Code excluded by `#[cfg(...)]` ([`cfg.alu`](../../src/aluminac/cfg.alu)) is skipped.
2. **Monomorphization** ([`mono/`](../../src/aluminac/mono)). Starting from `main` and other roots, functions are lowered to IR ([`ir.alu`](../../src/aluminac/ir.alu)), once for each combination of generic arguments. This step includes type checking, type inference, method and protocol resolution, and evaluation of `when` conditions and constants. Unused code is not checked, and generic code is only checked for the instances that are used. The entry point is `lower.alu`, which handles functions and expressions. The other files each cover one topic: `types.alu`, `operators.alu`, `control_flow.alu`, `calls.alu`, `coercions.alu`, `constants.alu`, `bounds.alu` (protocol bounds), `infer.alu` (inference of generic arguments), and `hints.alu` (hints for errors).
3. **Constant evaluation** ([`const_eval.alu`](../../src/aluminac/const_eval.alu)) is an IR interpreter that is invoked during monomorphization.
4. **Code generation** ([`codegen/`](../../src/aluminac/codegen)). Reachable functions (`reach.alu`) are translated to LLVM IR with the LLVM C API ([`llvm.alu`](../../src/aluminac/llvm.alu)). `abi.alu` implements the C calling conventions, and `debuginfo.alu` emits debug information. [`layout.alu`](../../src/aluminac/layout.alu) computes the size and alignment of types and is also used by the earlier steps.
5. **Linking**: LLVM emits an object file, which is linked by the C compiler.

[`analysis.alu`](../../src/aluminac/analysis.alu) implements editor features: go to definition, type information, and code completion. It runs the first two steps, which record their results in a [`Trace`](../../src/aluminac/trace.alu). The compiler itself does not use this module.

Target-specific properties are defined in [`target.alu`](../../src/aluminac/target.alu). [`toolchain.alu`](../../src/aluminac/toolchain.alu) selects the C compiler that links programs for the target.

The following invariants apply throughout the compiler:

- The AST and IR are allocated in an arena, which is freed when compilation ends.
- An invalid expression is reported once and lowered to an expression of type `!`. As `!` coerces to any type, this prevents follow-up errors.
- Lowering can be *tentative*, i.e. only used to determine the type of an expression during inference. Errors are discarded, and the expression is lowered again later. Do not cache results or perform one-time operations during tentative lowering.
- Lowered code must evaluate each operand exactly once. `CompilationUnit::check_evaluated_once` verifies this in all builds, unless `--no-verify` is specified.

## Diagnostics

Errors and warnings are defined in [`diagnostics.alu`](../../src/aluminac/diagnostics.alu). Spans include the macro expansion that they originate from, so that errors in macros are reported at the location where the macro is used.

Errors can have hints. Hints for unresolved names and syntax errors are in [`suggest.alu`](../../src/aluminac/suggest.alu), and hints for type errors are in [`mono/hints.alu`](../../src/aluminac/mono/hints.alu). Only add a hint if it is certain to apply. No hint is better than a misleading one.

## Tests

| Command | Description | Location |
| --- | --- | --- |
| `make test-features` | programs that must run successfully, or fail to compile with a specific error | `tests/aluminac/*.alu` |
| `make test-diag` | locations of errors and warnings, and hints | `tests/diag`, `tests/aluminac/hints.txt` |
| `make test-driver` | command line options | `tests/aluminac/driver.sh` |
| `make test-vscode` | Visual Studio Code extension (requires Node.js, not included in `make test`) | `tools/vscode-highlighting/test` |
| `make test-lang` | language tests | `tests/lang` |
| `make test-std`, `make test-libraries` | unit tests of the standard library and of `libraries` | in the source files |
| `make test-unit` | unit tests of the compiler | in the source files |
| `make test-docs`, `make test-guide` | examples in the library documentation and in `docs` | `sysroot`, `libraries`, `docs` |
| `make test-wasi` | standard library and language tests on WebAssembly (requires Node.js and the [wasi-sdk](https://github.com/WebAssembly/wasi-sdk), whose path is set with `WASI_SDK`) | in the source files, `tests/lang` |
| `make test-alumina-doc` | unit and golden tests of `alumina-doc` | `tools/alumina-doc`, `tests/alumina-doc` |
| `make test-debuginfo` | debug information, tested with lldb | `tests/debuginfo` |
| `make test-cross TARGET=<triple>` | standard library and language tests, compiled for another Linux platform (set `RUNNER` to an emulator if the host cannot run them) | in the source files, `tests/lang` |
| `make bootstrap` | checks that the compiler reproduces itself | |
| `make cross-check` | runs the feature tests with `alumina-boot` | |

Most test suites take a few seconds, while `test-features` and `cross-check` take a few minutes. Test suites can run in parallel (`make -j4 ...`). `make check` runs all checks that CI runs.

To run individual tests:

- `test-features`, `test-diag`, `test-debuginfo`, and `cross-check`: set `TEST_FILTER=<name>`.
- `test-std`, `test-lang`, `test-unit`, `test-libraries`, and `test-docs`: set `TEST_FLAGS="--filter <name>"`.

Every bug fix requires a test that fails without the fix. For miscompiled programs, add a file to `tests/aluminac`. For missing or incorrect errors, add a file to `tests/diag`. The expected errors are generated with `alumina-boot`:

```bash
python3 tools/diag.py --fix tests/diag/x.alu build/alumina-boot --sysroot sysroot
```

To investigate a miscompiled program:

- Compare its behavior with `alumina-boot`: `build/alumina-boot --sysroot sysroot main=x.alu -o x.c && cc -w x.c -o x -lm`
- Inspect the LLVM IR: `aluminac x.alu --emit-llvm -o x.ll`
