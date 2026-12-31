# Tests

- [`lang`](./lang/): language tests that are compiled into a single test program
  (`make test-lang`). Both compilers must pass them.
- [`diag`](./diag/): programs with comments that specify the expected errors and
  warnings on each line. `make test-diag` checks that aluminac reports an error
  or warning on each of these lines. `make test-boot-diag` checks that the
  errors and warnings of alumina-boot match exactly. To generate the comments,
  use `tools/diag.py --fix <file> <compiler>`.
- [`aluminac`](./aluminac/): programs with comments that specify the expected
  exit code, output, or error (`make test-features`). `make cross-check`
  compiles them with alumina-boot.
- [`alumina-doc`](./alumina-doc/): golden tests of the pages and errors that the
  documentation generator outputs (`make test-alumina-doc`). `run.py --update`
  updates the expected output.
- [`debuginfo`](./debuginfo/): programs that are run in lldb, with the expected
  values of variables (`make test-debuginfo`).

Unit tests are in the same files as the code that they test: `make test-std`
runs the tests in [`sysroot`](../sysroot/), and `make test-unit` runs the tests
in [`src/aluminac`](../src/aluminac/). `make test` runs all tests of aluminac,
and `make check` and `make check-boot` run all checks that CI runs. To run
individual tests, see [the overview of the test
suites](../docs/internals/README.md#tests).
