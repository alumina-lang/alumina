#!/usr/bin/env python3
"""Checks what aluminac says beyond the errors themselves: hints, and where
errors in the standard library come from.

Usage: hint_check.py <aluminac> [<cases file>]

The cases (hints.txt) are programs, each after lines starting with `>`, the
lines that the compiler has to print for it (without the indentation; `...`
stands for anything). There must be no other hints.
"""

import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor


def parse(path):
    cases = []
    expected, program = [], []
    for number, line in enumerate(open(path, encoding="utf-8"), 1):
        if line.startswith(">"):
            if any(l.strip() for l in program):
                cases.append((start, expected, "".join(program)))
                expected, program = [], []
            if not expected:
                start = number
            expected.append(line[1:].strip())
        elif not line.startswith("# "):
            program.append(line)
    cases.append((start, expected, "".join(program)))
    return cases


def check(aluminac, case):
    _, expected, program = case
    with tempfile.TemporaryDirectory() as directory:
        with open(os.path.join(directory, "main.alu"), "w", encoding="utf-8") as f:
            f.write(program.strip("\n") + "\n")
        result = subprocess.run(
            [aluminac, "main.alu", "-c", "-o", "main.o"],
            cwd=directory, capture_output=True, text=True, timeout=60,
        )
    lines = [line.strip() for line in result.stderr.splitlines()]
    problems = []
    patterns = [re.compile(".*".join(re.escape(p) for p in e.split("..."))) for e in expected]
    for text, pattern in zip(expected, patterns):
        if not any(pattern.fullmatch(line) for line in lines):
            problems.append(f"missing: {text}")
    for line in lines:
        if line.startswith("hint:") and not any(p.fullmatch(line) for p in patterns):
            problems.append(f"unexpected: {line}")
    if problems:
        problems.append(result.stderr)
    return problems


def main():
    aluminac = os.path.abspath(sys.argv[1])
    path = sys.argv[2] if len(sys.argv) > 2 else os.path.join(os.path.dirname(__file__), "hints.txt")
    cases = parse(path)
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        results = list(pool.map(lambda case: check(aluminac, case), cases))
    failed = 0
    for (line, _, _), problems in zip(cases, results):
        if problems:
            failed += 1
            print(f"{path}:{line}:\n  " + "\n  ".join(problems).replace("\n", "\n  "))
    print(f"hint check: {len(cases) - failed} passed; {failed} failed")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
