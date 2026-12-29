# How aluminac works

An overview for people who want to change the compiler. Two more documents are here: [development_log.md](./development_log.md) records what was found and decided while `aluminac` was written, with open issues, and [idiom_backlog.md](./idiom_backlog.md) lists places in its source that could be more idiomatic.

## Two compilers

[`alumina-boot`](../../src/alumina-boot) is the original compiler. It is written in Rust and generates C. [`aluminac`](../../src/aluminac) is the compiler that users get. It is written in Alumina and generates native code with LLVM 22. Both share the grammar ([`common/grammar.js`](../../common/grammar.js), for Tree-sitter) and the standard library ([`sysroot`](../../sysroot)).

`alumina-boot` is how `aluminac` is built from nothing, so:

- `aluminac`'s source and everything it uses in the standard library have to compile with `alumina-boot`. `make` finds out, as it always starts from there.
- `alumina-boot` is also the reference for what programs mean. Where the two differ and it is not on purpose, `aluminac` is wrong. It may accept more, such as code whose types `alumina-boot` cannot infer, as long as there is only one thing it can mean.
- `#[cfg(boot)]` is code for `alumina-boot` only. There is little of it, mostly where C and LLVM need different primitives.

The build has three stages: `alumina-boot` compiles `aluminac` to stage 1 (through C), stage 1 compiles stage 2, which is `build/debug/aluminac`, and for `make bootstrap`, stage 2 compiles stage 3. Stages 2 and 3 must be the same.

## From source to program

All the files of a program are compiled at once, with those of the standard library. `Compiler::compile` in [`main.alu`](../../src/aluminac/main.alu) runs the steps:

1. **Parsing** ([`frontend.alu`](../../src/aluminac/frontend.alu), [`parser/`](../../src/aluminac/parser)). Tree-sitter makes a syntax tree of each file. *Pass 1* walks it and registers all items in scopes ([`scope.alu`](../../src/aluminac/scope.alu)). *Pass 2* makes the AST ([`ast.alu`](../../src/aluminac/ast.alu)), with names resolved and macros expanded (`parser/expr.alu`). Code excluded by `#[cfg(...)]` ([`cfg.alu`](../../src/aluminac/cfg.alu)) is skipped.
2. **Monomorphization** ([`mono/`](../../src/aluminac/mono)). Starting from `main` and the other roots, functions are lowered to IR ([`ir.alu`](../../src/aluminac/ir.alu)) for each set of type arguments they are used with. This is where types are checked and inferred, methods and protocols are resolved, `when` is decided and constants are evaluated. Only code that is used is checked, and generic code only in the instances that are used. `lower.alu` starts at functions and expressions, and the rest is in a file for each topic: `types.alu`, `operators.alu`, `control_flow.alu`, `calls.alu`, `coercions.alu`, `constants.alu`, `bounds.alu` (what protocols ask of types), and `infer.alu`, which infers type arguments. `hints.alu` has what to do about errors.
3. **Constant evaluation** ([`const_eval.alu`](../../src/aluminac/const_eval.alu)) is an interpreter of the IR, which monomorphization calls.
4. **Code generation** ([`codegen/`](../../src/aluminac/codegen)). The functions that are reachable (`reach.alu`) are translated to LLVM IR, using LLVM's C API ([`llvm.alu`](../../src/aluminac/llvm.alu)). `abi.alu` has the C calling conventions and `debuginfo.alu` the debug information. [`layout.alu`](../../src/aluminac/layout.alu) decides on the sizes of types, for the earlier steps too.
5. **Linking**: LLVM writes an object file, and the C compiler links it.

[`analysis.alu`](../../src/aluminac/analysis.alu) answers questions about a program, for editors: what a name stands for, what type something has, and what could be written somewhere. It runs the first two steps, with a [`Trace`](../../src/aluminac/trace.alu) in which they note what they find out. The compiler itself does not use it.

What depends on the target is derived from [`target.alu`](../../src/aluminac/target.alu).

A few things to know when reading the code:

- The AST and IR are allocated in an arena and freed all at once at the end.
- An erroneous expression is reported where it is found and lowered to one of type `!`, which fits anywhere, so that there are no errors about the error.
- Lowering an expression can be *tentative*: done only to learn its type, for inference. Errors are dropped then, and it is lowered again for real. Anything that is done once and cached must therefore not be done tentatively.
- Lowered code must evaluate each operand once. `CompilationUnit::check_evaluated_once` verifies it, in all builds (unless `--no-verify` is given).

## Diagnostics

Errors and warnings go through [`diagnostics.alu`](../../src/aluminac/diagnostics.alu). A span knows the macro expansion that it comes from, so that errors in macros are shown where the macro is used.

An error can be followed by a hint. For unresolved names and syntax errors they are in [`suggest.alu`](../../src/aluminac/suggest.alu). A hint has to be right: if it may not be what the user meant, there should be none.

## Tests

| Command | What | Where |
| --- | --- | --- |
| `make test-features` | programs that must run, or fail to compile with some error | `tests/aluminac/*.alu` |
| `make test-diag` | where errors and warnings are, with hints | `tests/diag`, `tests/aluminac/hints.txt` |
| `make test-driver` | command line options | `tests/aluminac/driver.sh` |
| `make test-vscode` | the extension for Visual Studio Code (needs Node.js; not in `make test`) | `tools/vscode-highlighting/test` |
| `make test-lang` | the language | `tests/lang` |
| `make test-std`, `make test-libraries` | the standard library and `libraries` | in the source |
| `make test-unit` | functions of the compiler | in the source |
| `make test-docs`, `make test-guide` | the examples in the library's documentation and in `docs` | |
| `make test-wasi` | the standard library and the language in WebAssembly (with Node.js and [wasi-sdk](https://github.com/WebAssembly/wasi-sdk) in `WASI_SDK`) | in the source, `tests/lang` |
| `make test-alumina-doc` | the documentation generator | `tools/alumina-doc`, `tests/alumina-doc` |
| `make test-debuginfo` | programs in lldb | `tests/debuginfo` |
| `make bootstrap` | the compiler compiles itself to the same code | |
| `make cross-check` | the feature tests with `alumina-boot` | |

They can run side by side (`make -j4 ...`), and most take a few seconds, but `test-features` and `cross-check` a few minutes. To run only some of the tests, use `TEST_FILTER=<name>` with `test-features`, `test-diag`, `test-debuginfo` and `cross-check`, and `TEST_FLAGS="--filter <name>"` with `test-std`, `test-lang`, `test-unit`, `test-libraries` and `test-docs`. `make check` runs everything that CI does.

Fixing a bug starts with a test that fails. For a program that is compiled wrong, that is a file in `tests/aluminac`; for a missing or wrong error, one in `tests/diag`, whose expected errors are those of `alumina-boot` (`python3 tools/diag.py --fix tests/diag/x.alu build/alumina-boot --sysroot sysroot` writes them).

To find out why a program behaves differently than it should:

- compile it with `alumina-boot` and compare: `build/alumina-boot --sysroot sysroot main=x.alu -o x.c && cc -w x.c -o x -lm`;
- look at the LLVM IR: `aluminac x.alu --emit-llvm -o x.ll`.
