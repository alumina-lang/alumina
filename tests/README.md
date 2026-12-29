# Tests

- [`lang`](./lang/): tests of the language, compiled into one test program
  (`make test-lang`). Both compilers must agree on them.
- [`diag`](./diag/): programs for which the compiler should report something,
  with the errors and warnings in comments on the lines they are for. `make
  test-diag` checks that aluminac reports an error or warning on each of these
  lines, `make test-boot-diag` that alumina-boot reports exactly these
  (`tools/diag.py --fix <file> <compiler>` writes the comments).
- [`aluminac`](./aluminac/): programs with the exit code, output or error they
  should have in comments (`make test-features`; `make cross-check` compiles
  them with alumina-boot).
- [`alumina-doc`](./alumina-doc/): golden tests of the pages and errors that the
  documentation generator outputs (`make test-alumina-doc`). `run.py --update`
  updates the expected output.
- [`debuginfo`](./debuginfo/): programs run in lldb, with the values it should
  show (`make test-debuginfo`).

The standard library's tests are next to its code, in
[`sysroot`](../sysroot/) (`make test-std`), and those of aluminac itself in
[`src/aluminac`](../src/aluminac/) (`make test-unit`). `make test` runs all of
aluminac's tests, `make check` everything that CI does.
`TEST_FILTER=<part of a name>` picks tests.
