#!/usr/bin/env python3
"""
Check the errors and warnings of aluminac for the programs in tests/diag.

The expected errors and warnings are in a comment at the end of the line that
they are reported on, with their lint if they have one:

    let a = 1;  // diag: warning(unused_variable): "unused variable `a`"

An error or a warning outside of the program, e.g. in the standard library, is
expected on the line of the first note that is in the program. The first line of
the program is `//! exit_code: 1` if it must not compile. `//! extra_args: [...]`
specifies additional arguments for aluminac.

Usage: tests/aluminac/diag_check.py [--fix] [aluminac] [filter]

With --fix, the comments are replaced with the current errors and warnings. Check
the changes, as this also accepts incorrect ones.
"""

import json
import os
import re
import subprocess
import sys
import tempfile
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor

ARGS = [a for a in sys.argv[1:] if a != "--fix"]
FIX = "--fix" in sys.argv[1:]
ALUMINAC = ARGS[0] if len(ARGS) > 0 else "build/debug/aluminac"
FILTER = ARGS[1] if len(ARGS) > 1 else ""
DIAG_DIR = "tests/diag"

COMMENT_RE = re.compile(r"\s*// diag: (.*)$")
DIAG_RE = re.compile(r'(error|warning)(?:\((\w+)\))?: ("(?:[^"\\]|\\.)*")(?:, |$)')
DIRECTIVE_RE = re.compile(r"^//!\s*(\w+):\s*(.*)$", flags=re.MULTILINE)


def parse_comment(line):
    """The errors and warnings that are expected on a line."""
    comment = COMMENT_RE.search(line)
    if not comment:
        return []
    if DIAG_RE.sub("", comment[1]):
        raise ValueError(f"invalid comment: {comment[1]}")
    return sorted((level, lint, json.loads(message)) for level, lint, message in DIAG_RE.findall(comment[1]))


def format_comment(diags):
    return ", ".join(
        level + (f"({lint})" if lint else "") + ": " + json.dumps(message, ensure_ascii=False)
        for level, lint, message in diags
    )


def run(path, directives):
    """The errors and warnings of a program by line, problems, and the exit code."""
    extra_args = json.loads(directives.get("extra_args", "[]"))
    with tempfile.TemporaryDirectory() as tmp:
        proc = subprocess.run(
            [ALUMINAC, "--sysroot", "sysroot", "--diagnostics", "json", "-o", os.path.join(tmp, "out"),
             *extra_args, f"main={path}"],
            stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=300,
        )

    by_line = defaultdict(list)
    problems = []
    seen = set()
    for line in proc.stderr.splitlines():
        try:
            diag = json.loads(line)
        except ValueError:
            problems.append(f"  unexpected output: {line}")
            continue
        places = [p for p in [diag, *diag["related"]] if os.path.normpath(p.get("file", "")) == path]
        if diag["level"] not in ("error", "warning"):
            continue
        if not places:
            problems.append(f"  {diag['level']} outside of the program: {diag['message']}")
            continue
        key = (diag["level"], diag["message"], places[0]["line"], places[0]["column"])
        if key in seen:
            problems.append(f"  line {key[2]}: {key[0]} reported more than once: {key[1]}")
        seen.add(key)
        by_line[key[2]].append((diag["level"], diag.get("lint", ""), diag["message"]))
    return {line: sorted(diags) for line, diags in by_line.items()}, problems, proc.returncode


def check(name):
    """The differences from what a test expects."""
    path = os.path.join(DIAG_DIR, name)
    with open(path) as f:
        contents = f.read()
    directives = dict(DIRECTIVE_RE.findall(contents))
    actual, problems, exit_code = run(path, directives)

    if FIX:
        directives.pop("exit_code", None)
        if exit_code != 0:
            directives["exit_code"] = str(exit_code)
        lines = []
        for number, line in enumerate(contents.rstrip("\n").split("\n"), start=1):
            line = COMMENT_RE.sub("", line)
            if number in actual:
                line += "  // diag: " + format_comment(actual[number])
            lines.append(line)
        lines = [line for line in lines if not DIRECTIVE_RE.match(line)]
        lines = [f"//! {key}: {value}" for key, value in sorted(directives.items())] + lines
        with open(path, "w") as f:
            f.write("\n".join(lines) + "\n")
        return problems

    for number, line in enumerate(contents.split("\n"), start=1):
        expected = parse_comment(line)
        if expected != actual.get(number, []):
            problems.append(f"  line {number}: expected: {format_comment(expected) or 'nothing'}")
            problems.append(f"  line {number}: actual:   {format_comment(actual.get(number, [])) or 'nothing'}")
    expected_exit_code = int(directives.get("exit_code", "0"))
    if exit_code != expected_exit_code:
        problems.append(f"  exit code {exit_code}, expected {expected_exit_code}")
    return problems


def main():
    names = [n for n in sorted(os.listdir(DIAG_DIR)) if n.endswith(".alu") and FILTER in n]
    failed = 0
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        for name, problems in zip(names, pool.map(check, names)):
            if problems:
                failed += 1
                print(f"{name}: FAIL")
                print("\n".join(problems))

    print(f"\ndiagnostics check: {len(names) - failed} passed; {failed} failed")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
