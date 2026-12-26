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
    "$ALUMINAC" --target "$@" --cfg threading --cfg coroutines --no-sysroot --check --diagnostics json sysroot 2>&1 | python3 -c '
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
    check $target & PIDS+=($!)
    check $target --debug --test --cfg test_std & PIDS+=($!)
done
FAIL=0
for pid in "${PIDS[@]}"; do
    wait "$pid" || FAIL=1
done
[ $FAIL = 0 ] && echo "The standard library has no errors."
exit $FAIL
