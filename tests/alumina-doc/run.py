#!/usr/bin/env python3
"""The tests of alumina-doc: run.py [--update] <alumina-doc>

library.alu has something of everything. What the pages and the tests that are generated from it have
to be is in expected/ (without the parts that are the same on all pages); errors.alu has all that can
be wrong, and the messages are in expected/errors.txt. `--update` writes these files.
"""

import difflib
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
EXPECTED = os.path.join(HERE, "expected")
VOID = {"br", "hr", "img", "input", "link", "meta"}


def run(tool, name, output):
    # (In this directory, so that the paths are the same everywhere.)
    return subprocess.run(
        [tool, "--output", output, "--base-url", "https://example.com/", f"{name}={name}.alu"],
        cwd=HERE, capture_output=True, text=True, timeout=60,
    )


def read(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def check_nesting(name, page):
    """Every element ends where it has to, and all IDs are different."""
    stack = []
    for end, tag in re.findall(r"<(/?)([a-z][a-z0-9]*)", page):
        if tag in VOID:
            continue
        if not end:
            stack.append(tag)
        elif not stack or stack.pop() != tag:
            return [f"{name}: </{tag}> does not end anything"]
    ids = re.findall(r' id="([^"]*)"', page)
    return [f"{name}: <{tag}> has no end" for tag in stack] + [
        f"{name}: there are several {i}" for i in sorted({i for i in ids if ids.count(i) > 1})
    ]


def without_common_parts(page):
    nav = page[page.index("<nav>"):page.index("</nav>")]
    return "\n".join([
        re.search(r"<title>.*</title>", page)[0],
        re.search(r'<meta name="description".*', page)[0],
        re.search(r'<link rel="canonical".*', page)[0],
        *re.findall(r"<h[12]>.*|<li>.*", nav),
        page[page.index("<main"):page.index("</main>")],
    ])


def main():
    args = sys.argv[1:]
    update = "--update" in args
    tool = os.path.abspath([a for a in args if a != "--update"][0])
    results, problems = {}, []

    with tempfile.TemporaryDirectory() as output:
        done = run(tool, "library", output)
        if done.returncode != 0 or done.stdout or done.stderr:
            sys.exit(f"library.alu: exit code {done.returncode}\n{done.stdout}{done.stderr}")
        html = os.path.join(output, "html")
        for directory, _, files in sorted(os.walk(html)):
            for file in sorted(files):
                path = os.path.join(directory, file)
                name = os.path.relpath(path, html).replace(os.sep, "-")
                content = read(path)
                if file.endswith(".html"):
                    problems += check_nesting(name, content)
                    content = without_common_parts(content)
                results[name] = content
        results["doctest.alu"] = read(os.path.join(output, "doctest.alu"))

    with tempfile.TemporaryDirectory() as output:
        done = run(tool, "errors", output)
        results["errors.txt"] = done.stderr
        if done.returncode != 1:
            problems.append(f"errors.alu: exit code {done.returncode}")
        if os.listdir(output):
            problems.append("errors.alu: there is output")

    if update:
        os.makedirs(EXPECTED, exist_ok=True)
        for old in set(os.listdir(EXPECTED)) - set(results):
            os.remove(os.path.join(EXPECTED, old))
        for name, content in results.items():
            with open(os.path.join(EXPECTED, name), "w", encoding="utf-8") as f:
                f.write(content)
    for name in sorted(set(results) | set(os.listdir(EXPECTED))):
        path = os.path.join(EXPECTED, name)
        expected = read(path) if os.path.exists(path) else ""
        diff = list(difflib.unified_diff(
            expected.splitlines(), results.get(name, "").splitlines(), f"expected/{name}", "is", lineterm=""))
        if diff:
            problems.append("\n".join(diff))

    print("\n".join(problems))
    print(f"alumina-doc: {len(results)} files, {len(problems)} problems")
    sys.exit(1 if problems else 0)


main()
