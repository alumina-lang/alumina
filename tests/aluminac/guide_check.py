#!/usr/bin/env python3
"""Compile and run the examples in Markdown documents (those in docs).

Usage: guide_check.py <aluminac> <file.md>...

Every ```rust block is a program: one of items without a `main` gets one, and
one with statements is the body of `main`. The functions, constants and statics
in it are used, as the compiler does not check what is not (except for generic
functions, macros and protocols' methods, which the example must use to have
them checked). What follows `rust,` in the
fence says what else to expect:

    no_run        only compile it
    compile_fail  there must be an error (that of `// error: ...`, if given)
    panics        the program must panic
    exit=<n>      the program must exit with <n>
    ignore        not a program
    file=<name>   a file of a program with several, all of those in the
                  document, whose tests must pass

Comments after `println!(...);` say what is printed: `// 6` or `// prints 6`.
They must be lines of the output, in this order.
"""
import concurrent.futures, os, re, subprocess, sys, tempfile

FENCE = re.compile(r"^( *)```rust(?:,(\S+))?\n(.*?)^\1```$", re.M | re.S)
ITEM = re.compile(r"(fn|struct|enum|union|protocol|impl|type|const|static|macro|mod|use|extern|#\[|//|\}|\s|$)")
USED = re.compile(r"^(fn|const|static) (\w+)(?:\(|:| =)|^(?:impl|mod) (\w+) \{$|^    (fn|const|static) (\w+)(?:\(|:| =)|^\}", re.M)
TAG = re.compile(r"no_run|compile_fail|panics|ignore|exit=\d+|file=\w+\.alu")
PRINTED = re.compile(r"println!\(.*\);\s*// (?:prints )?\"?(.*?)\"?$")


def examples(path):
    text = open(path, encoding="utf-8").read()
    for m in FENCE.finditer(text):
        indent = len(m.group(1))
        code = "".join(line[indent:] for line in m.group(3).splitlines(True))
        yield text.count("\n", 0, m.start()) + 1, (m.group(2) or "").split(","), code


def uses(code):
    """Statements that use the functions and constants that are not generic."""
    impl, names = None, []
    generic = set(re.findall(r"^(?:struct|enum|union) (\w+)<", code, re.M))
    for m in USED.finditer(code):
        if m.group(3):
            impl = m.group(3)
        elif m.group(4):
            if impl and impl not in generic:
                names.append(f"{impl}::{m.group(5)}")
        elif m.group(1):
            # (There may be another one for other platforms.)
            before = code[:m.start()].splitlines()
            if m.group(2) not in ("main", "_") and not (before and before[-1].startswith("#[cfg")):
                names.append(m.group(2))
        else:
            impl = None
    return " ".join(f"let _ = {name};" for name in names)


def program(code, line):
    # (Lines keep their numbers in the document.)
    use = uses(code)
    if "#[test]" in code or re.search(r"^(#\[.*\]\s*)?fn main\b", code, re.M):
        return "\n" * line + code + f"\n#[export] fn used_by_guide_check() {{ {use} }}\n"
    if all(ITEM.match(l) for l in code.splitlines()):
        return "\n" * line + code + f"\nfn main() {{ {use} }}\n"
    return "\n" * (line - 1) + "#[allow(unused_variable)] fn main() {\n" + code + f"\n;{use}}}\n"


def check(aluminac, path, line, tags, code):
    if "ignore" in tags or any(t.startswith("file=") for t in tags):
        return None
    with tempfile.TemporaryDirectory() as tmp:
        source, exe = os.path.join(tmp, "guide.alu"), os.path.join(tmp, "guide")
        with open(source, "w", encoding="utf-8") as f:
            f.write(program(code, line))
        flags = ["--cfg", "threading"] if "thread" in code else []
        if "fn*" in code:
            flags += ["--cfg", "coroutines"]
        if "#[test]" in code:
            flags.append("--test")
        if "no_run" in tags:
            flags.append("-c") # (What it links to may not be there.)
        r = subprocess.run([aluminac, *flags, source, "-o", exe], capture_output=True, text=True, errors="replace")
        output = (r.stdout + r.stderr).replace(source, path)
        if "compile_fail" in tags:
            if r.returncode != 1 or "error:" not in output:
                return "it compiles\n"
            # (Not where the line, with its comment, is shown.)
            errors = "\n".join(re.findall(r"^error: .*", output, re.M))
            missing = [e for e in re.findall(r"// (error: .*)", code) if e not in errors]
            return f"there is no `{missing[0]}`, but\n{output}" if missing else None
        if r.returncode != 0:
            return output
        if "no_run" in tags:
            return None
        try:
            r = subprocess.run([exe], capture_output=True, text=True, errors="replace", timeout=20)
        except subprocess.TimeoutExpired:
            return "it does not end\n"
        if "panics" in tags:
            return None if "panic" in r.stderr else "it does not panic\n"
        expected = next((int(t[5:]) for t in tags if t.startswith("exit=")), 0)
        if r.returncode != expected:
            return f"it exits with {r.returncode}\n{r.stdout}{r.stderr}"
        lines = iter(r.stdout.splitlines())
        for text in code.splitlines():
            m = PRINTED.search(text)
            if m and m.group(1) not in lines:
                return f"it does not print `{m.group(1)}`; the output is\n{r.stdout}"
    return None


def check_files(aluminac, path):
    """The program of the `file=` blocks, and its tests."""
    files = {}
    for line, tags, code in examples(path):
        for tag in tags:
            if tag.startswith("file="):
                files[tag[5:]] = "\n" * line + code
    if not files:
        return None
    with tempfile.TemporaryDirectory() as tmp:
        for name, code in files.items():
            with open(os.path.join(tmp, name), "w", encoding="utf-8") as f:
                f.write(code)
        for command in ([aluminac, *files, "-o", "program"], [aluminac, "--debug", "--test", *files, "-o", "tests"], ["./tests"]):
            r = subprocess.run(command, cwd=tmp, capture_output=True, text=True, errors="replace", timeout=60)
            if r.returncode != 0 or "warning:" in r.stderr:
                return f"{' '.join(command)}\n{r.stdout}{r.stderr}"
    return None


def main():
    aluminac, *paths = sys.argv[1:]
    aluminac = os.path.abspath(aluminac)
    jobs = [(aluminac, p, *e) for p in paths for e in examples(p)]
    malformed = 0
    for path in paths:
        fences = re.findall(r"^\s*```\s*(rust\b.*)$", open(path, encoding="utf-8").read(), re.M)
        if len(fences) != sum(j[1] == path for j in jobs):
            malformed += 1
            print(f"{path}: FAIL: a block that is not closed, or has more than `rust,<tags>` in the fence")
    for job in jobs:
        for tag in job[3]:
            if tag and not TAG.fullmatch(tag):
                malformed += 1
                print(f"{job[1]}:{job[2]}: FAIL: unknown tag `{tag}`")
    if malformed:
        sys.exit(1)

    failed = 0
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
        for job, message in zip(jobs, pool.map(lambda j: check(*j), jobs)):
            if message is not None:
                failed += 1
                print(f"{job[1]}:{job[2]}: FAIL: {message}")
    for path in paths:
        message = check_files(aluminac, path)
        if message is not None:
            failed += 1
            print(f"{path}: FAIL: {message}")
    skipped = sum("ignore" in j[3] for j in jobs)
    print(f"guide check: {len(jobs) - skipped - failed} passed; {failed} failed; {skipped} ignored")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
