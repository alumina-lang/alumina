# Tests

- [`lang`](./lang/): language tests that are compiled into a single test program
  (`make test-lang`).
- [`diag`](./diag/): programs with comments that specify the expected errors and
  warnings on each line, which must match exactly (`make test-diag`). To
  generate the comments, use `tests/aluminac/diag_check.py --fix <aluminac>
  <filter>`.
- [`aluminac`](./aluminac/): programs with comments that specify the expected
  exit code, output, or error (`make test-features`).
- [`alumina-doc`](./alumina-doc/): golden tests of the pages and errors that the
  documentation generator outputs (`make test-alumina-doc`). `run.py --update`
  updates the expected output.
- [`debuginfo`](./debuginfo/): programs that are run in lldb, with the expected
  values of variables (`make test-debuginfo`).

Unit tests are in the same files as the code that they test: `make test-std`
runs the tests in [`sysroot`](../sysroot/), and `make test-unit` runs the tests
in [`src/aluminac`](../src/aluminac/). `make test` runs all tests of aluminac,
and `make check` runs all checks that CI runs. To run
individual tests, see [the overview of the test
suites](../docs/internals/README.md#tests).
