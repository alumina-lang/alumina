#!/usr/bin/env bash
# All of the standard library compiles, on each platform: also what is not
# tested, and what is for other platforms than this one.
#
#   ./tests/aluminac/sysroot_check.sh <aluminac>
#
# (Except for the bindings of libc, which are generated. Some of C's macros
# have no translation there; those that matter are in `libc/mod.alu`.)
set -u
ALUMINAC=$1

check() {
    "$ALUMINAC" --target "$@" --no-sysroot --check --diagnostics json sysroot 2>&1 | python3 -c '
import json, sys
ok = True
for line in sys.stdin:
    d = json.loads(line)
    if d["level"] == "error" and not (d.get("file") or "").endswith("libc/bindings.alu"):
        print(sys.argv[1] + ": {file}:{line}:{column}: {message}".format(**d))
        ok = False
sys.exit(not ok)' "$*"
}

PIDS=()
for target in x86_64-unknown-linux-gnu aarch64-unknown-linux-gnu x86_64-unknown-linux-musl aarch64-unknown-linux-musl aarch64-apple-darwin; do
    check $target --cfg threading --cfg coroutines & PIDS+=($!)
    check $target --cfg threading --cfg coroutines --debug --test --cfg test_std & PIDS+=($!)
done
# (It has no coroutines, and no threads either, but without `threading`, what
# starts one is an error on purpose.)
check wasm32-wasip1 --cfg threading & PIDS+=($!)
check wasm32-wasip1 --cfg threading --debug --test --cfg test_std & PIDS+=($!)
FAIL=0
for pid in "${PIDS[@]}"; do
    wait "$pid" || FAIL=1
done
[ $FAIL = 0 ] && echo "The standard library has no errors."
exit $FAIL
