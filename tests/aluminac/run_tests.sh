#!/bin/bash
# Test runner for aluminac (self-hosted compiler) feature tests.
#
# Each .alu file in this directory is compiled with aluminac and executed.
# Exit code 0 = pass, non-zero = fail. Compile failures also count as fails
# unless the filename contains "compile_fail".
#
# Usage:
#   ./tests/aluminac/run_tests.sh [path-to-aluminac] [filter]
#
# With SHARD=i/n (i from 0), only every n-th test is run, starting from i, so
# that n runs side by side cover them all.
#
# Examples:
#   ./tests/aluminac/run_tests.sh build/debug/aluminac
#   ./tests/aluminac/run_tests.sh build/debug/aluminac mixin

set -u

ALUMINAC="${1:-build/debug/aluminac}"
FILTER="${2:-}"
TESTDIR="$(dirname "$0")"
TMPDIR="${TMPDIR:-/tmp}"
PASS=0
FAIL=0
SKIP=0
FAILURES=""

if [ ! -x "$ALUMINAC" ]; then
    echo "error: $ALUMINAC not found or not executable"
    echo "hint: make (or \`make test-features\`)"
    exit 1
fi

SHARD="${SHARD:-0/1}"
if ! [[ "$SHARD" =~ ^(0|[1-9][0-9]*)/[1-9][0-9]*$ ]] || [ "${SHARD%/*}" -ge "${SHARD#*/}" ]; then
    echo "error: SHARD is <i>/<n>, with i from 0 to n - 1 (not \`$SHARD\`)"
    exit 1
fi
INDEX=-1

for src in "$TESTDIR"/*.alu; do
    name="$(basename "$src" .alu)"
    INDEX=$((INDEX + 1))
    if [ $((INDEX % ${SHARD#*/})) -ne "${SHARD%/*}" ]; then
        SKIP=$((SKIP + 1))
        continue
    fi

    # Filter
    if [ -n "$FILTER" ] && [[ "$name" != *"$FILTER"* ]]; then
        SKIP=$((SKIP + 1))
        continue
    fi

    printf "test %-40s ... " "$name"

    out="$TMPDIR/aluminac_test_$name"

    # Extract extra flags from test file (// ALUMINAC_FLAGS: ...)
    extra_flags=""
    flags_line=$(grep -m1 '^// ALUMINAC_FLAGS:' "$src" || true)
    if [ -n "$flags_line" ]; then
        extra_flags="${flags_line#// ALUMINAC_FLAGS:}"
        # (Objects that make builds are next to the compiler, in its profile.)
        extra_flags="${extra_flags//build\/debug\//$(dirname "$ALUMINAC")/}"
    fi
    # Tests are freestanding unless they ask for the standard library.
    if [[ "$extra_flags" != *"--sysroot "* ]]; then
        extra_flags="--no-sysroot $extra_flags"
    fi

    # A C helper (c/<name>.c), compiled and linked in.
    if [ -f "$TESTDIR/c/$name.c" ]; then
        if ! ${CC:-cc} -c -o "$out.helper.o" "$TESTDIR/c/$name.c"; then
            echo "FAIL (C helper)"
            FAIL=$((FAIL + 1))
            FAILURES="$FAILURES\n  $name: C helper failed to compile"
            continue
        fi
        extra_flags="$extra_flags --link-args $out.helper.o"
    fi

    # Extract expected exit code (// EXPECTED_EXIT: N), default 0
    expected_rc=0
    exit_line=$(grep -m1 '^// EXPECTED_EXIT:' "$src" || true)
    if [ -n "$exit_line" ]; then
        expected_rc=$(echo "${exit_line#// EXPECTED_EXIT:}" | tr -d ' ')
    fi

    # Compile
    if ! compile_output=$($ALUMINAC "$src" -o "$out" $extra_flags 2>&1); then
        if [[ "$name" == *"compile_fail"* ]]; then
            # Every `// EXPECTED_ERROR: <text>` line must appear in the
            # compiler's output, so a test cannot pass by failing for an
            # unrelated reason.
            missing=""
            while IFS= read -r expected; do
                expected="${expected#// EXPECTED_ERROR: }"
                if [[ "$compile_output" != *"$expected"* ]]; then
                    missing="$expected"
                    break
                fi
            done < <(grep '^// EXPECTED_ERROR: ' "$src" || true)
            # `// EXPECTED_ERROR_COUNT: N`: exactly N errors (no cascades).
            count_line=$(grep -m1 '^// EXPECTED_ERROR_COUNT:' "$src" || true)
            error_count=$(echo "$compile_output" | grep -c '^error' || true)
            if [ -z "$missing" ] && [ -n "$count_line" ] && [ "$error_count" != "$(echo "${count_line#// EXPECTED_ERROR_COUNT:}" | tr -d ' ')" ]; then
                missing="${count_line#// } (found $error_count)"
            fi
            if [ -n "$missing" ]; then
                echo "FAIL (missing expected error: $missing)"
                FAIL=$((FAIL + 1))
                FAILURES="$FAILURES\n  $name: missing expected error: $missing"
                echo "$compile_output" | head -5 | sed 's/^/    /'
            else
                echo "ok (expected compile failure)"
                PASS=$((PASS + 1))
            fi
        else
            echo "FAIL (compile error)"
            FAIL=$((FAIL + 1))
            FAILURES="$FAILURES\n  $name: compile error"
            # Show compiler output for diagnosis
            $ALUMINAC "$src" -o "$out" $extra_flags 2>&1 | head -5 | sed 's/^/    /'
        fi
        continue
    fi

    # `// EXPECTED_QUIET`: the compiler must print nothing (no warnings or notes).
    if grep -q '^// EXPECTED_QUIET' "$src" && [ -n "$compile_output" ]; then
        echo "FAIL (unexpected compiler output)"
        FAIL=$((FAIL + 1))
        FAILURES="$FAILURES\n  $name: unexpected compiler output"
        echo "$compile_output" | head -5 | sed 's/^/    /'
        rm -f "$out"
        continue
    fi

    # Run
    "$out"
    rc=$?
    rm -f "$out" "$out.helper.o"

    if [ "$rc" -eq "$expected_rc" ]; then
        echo "ok"
        PASS=$((PASS + 1))
    else
        echo "FAIL (exit $rc, expected $expected_rc)"
        FAIL=$((FAIL + 1))
        FAILURES="$FAILURES\n  $name: exit code $rc (expected $expected_rc)"
    fi
done

echo ""
echo "test result: $PASS passed; $FAIL failed; $SKIP filtered out"

if [ "$FAIL" -gt 0 ]; then
    echo -e "\nfailures:$FAILURES"
    exit 1
fi
