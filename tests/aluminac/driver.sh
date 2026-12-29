#!/bin/bash
# Tests of aluminac's command line: how it finds the standard library, and what
# it says when something is wrong with the arguments or the files.
#
# Usage:
#   ./tests/aluminac/driver.sh [path-to-aluminac]

set -u

ALUMINAC="$(realpath "${1:-build/debug/aluminac}")"
SYSROOT="$(realpath "$(dirname "$0")/../../sysroot")"
FAIL=0
unset ALUMINA_SYSROOT

DIR="$(mktemp -d)"
trap 'rm -rf "$DIR"' EXIT
cd "$DIR" || exit 1

# check <name> <expected exit code> <expected part of the output> <command...>
check() {
    local name="$1" code="$2" expected="$3" output actual
    shift 3
    output="$("$@" 2>&1)"
    actual=$?
    if [ "$actual" -eq "$code" ] && [[ "$output" == *"$expected"* ]]; then
        echo "test $name ... ok"
    else
        echo "test $name ... FAIL (exit code $actual, expected $code and \`$expected\`)"
        echo "$output" | sed 's/^/    /'
        FAIL=$((FAIL + 1))
    fi
}

# compile_and_run <aluminac> [options...]
compile_and_run() {
    rm -f hello
    "$@" hello.alu -o hello && ./hello
}

cat > hello.alu <<'ALU'
fn main() {
    println!("Hello, world!");
}
ALU

echo 'fn main() {}' > other.alu
echo '#[export] fn helper() -> i32 { 1 }' > no_main.alu

# (Neither the method nor the local function is the program's `main`.)
cat > only_main.alu <<'ALU'
struct Method {}
impl Method {
    fn main(self: &Method) -> i32 { 1 }
}

fn main() {
    fn local() -> i32 {
        fn main() -> i32 { 2 }
        main()
    }
    println!("{} {}", Method {}.main(), local());
}
ALU

echo '#[export] fn main(_argc: i32, _argv: &&u8) -> i32 { 7 }' > exported_main.alu
cat > link_name_main.alu <<'ALU'
#[export]
#[cfg_attr(target_os = "macos", link_name("_main"))]
#[cfg_attr(not(target_os = "macos"), link_name("main"))]
fn start(_argc: i32, _argv: &&u8) -> i32 { 9 }
ALU
echo 'mod inner { fn main() {} }' > inline_module_main.alu

# An installation: the standard library is found next to the compiler, also
# through a symbolic link to it.
mkdir -p prefix/bin prefix/share links
cp "$ALUMINAC" prefix/bin/aluminac
cp -R "$SYSROOT" prefix/share/alumina
ln -s ../prefix/bin/aluminac links/aluminac
# A compiler on its own.
cp "$ALUMINAC" alone

check version 0 "aluminac " "$ALUMINAC" --version
check help 0 "Usage: aluminac" "$ALUMINAC" --help
check sysroot_in_repository 0 "Hello, world!" compile_and_run "$ALUMINAC"
check sysroot_installed 0 "Hello, world!" compile_and_run prefix/bin/aluminac
check sysroot_through_link 0 "Hello, world!" compile_and_run links/aluminac
check sysroot_option 0 "Hello, world!" compile_and_run ./alone --sysroot "$SYSROOT"
check sysroot_environment 0 "Hello, world!" compile_and_run env ALUMINA_SYSROOT="$SYSROOT" ./alone
check no_sysroot 1 "could not resolve the path \`println\`" "$ALUMINAC" --no-sysroot hello.alu
check no_sysroot_object 0 "" ./alone --no-sysroot -c no_main.alu -o no_main.o
check sysroot_not_found 1 "cannot find the standard library" ./alone hello.alu
check sysroot_wrong 1 "cannot read the standard library in \`nowhere\`" "$ALUMINAC" --sysroot nowhere hello.alu
check no_source_files 1 "no source files" "$ALUMINAC"
check no_main 1 "the program has no \`main\` function" "$ALUMINAC" no_main.alu
check no_main_object 0 "" "$ALUMINAC" -c no_main.alu -o no_main.o
compile_and_run_only_main() {
    "$ALUMINAC" only_main.alu -o only_main && ./only_main
}
check other_functions_named_main 0 "1 2" compile_and_run_only_main
compile_and_run_exported_main() {
    "$ALUMINAC" exported_main.alu -o exported_main && ./exported_main
}
check exported_main 7 "" compile_and_run_exported_main
compile_and_run_link_name_main() {
    "$ALUMINAC" link_name_main.alu -o link_name_main && ./link_name_main
}
check link_name_main 9 "" compile_and_run_link_name_main
check inline_module_main 1 "the program has no \`main\` function" "$ALUMINAC" inline_module_main.alu
check multiple_mains 1 "multiple \`main\` functions found" "$ALUMINAC" hello.alu other.alu
check missing_source_file 1 "cannot read \`missing.alu\`" "$ALUMINAC" missing.alu
check command_as_in_other_languages 1 "file \`run\` not found; aluminac has no subcommands, use \`aluminac --run program.alu\`" "$ALUMINAC" run hello.alu
check unknown_option 1 "unknown option \`--nope\`" "$ALUMINAC" --nope hello.alu
check output_directory_missing 1 "cannot write \`nowhere/hello\`" "$ALUMINAC" hello.alu -o nowhere/hello
check intel_syntax 0 "mov	eax, 1" "$ALUMINAC" no_main.alu --target x86_64-unknown-linux-gnu -S -masm=intel -o /dev/stdout
compile_and_run_native() {
    "$ALUMINAC" hello.alu -o native -O2 --target-cpu native && ./native
}
check target_cpu_native 0 "Hello, world!" compile_and_run_native
case "$(uname -m)" in
    x86_64) other=aarch64-unknown-linux-gnu ;;
    *) other=x86_64-unknown-linux-gnu ;;
esac
check target_cpu_not_native 1 "cannot be used when cross-compiling" "$ALUMINAC" hello.alu --target "$other" --target-cpu native -c -o other.o
# WebAssembly, where addresses have 32 bits
cat > wasm.alu <<'ALU'
struct Pair { pointer: &u8, length: usize, wide: u64 }
#[export] fn second(pairs: &[Pair]) -> u64 { pairs[1].wide }
ALU
echo '#[export] fn large() -> usize { 0x100000000usize }' > wasm_large.alu
check wasm_layout 0 "i64.load	24" "$ALUMINAC" wasm.alu --no-sysroot --target wasm32-wasip1 -O1 -S -o /dev/stdout
check wasm_usize 1 "4294967296 does not fit into usize" "$ALUMINAC" wasm_large.alu --no-sysroot --target wasm32-wasip1 -c -o wasm.o
check c_compiler 1 "linking failed (C compiler: \`false\`" env CC=false "$ALUMINAC" hello.alu -o with_cc
# (Paths are quoted for the shell, and the runtime support of coroutines is
# linked.)
cat > coroutine.alu <<'ALU'
fn* numbers() -> Coroutine<i32> { yield 1; yield 2; }

fn main() {
    let numbers = numbers();
    defer numbers.close();
    for i in numbers { println!("number {}", i); }
}
ALU
compile_and_run_in_directory() {
    mkdir -p "it's \$here" && "$ALUMINAC" "$@" -o "it's \$here/a b" && "./it's \$here/a b" && ls "it's \$here"
}
check quoted_paths 0 "Hello, world!
a b" compile_and_run_in_directory hello.alu
check coroutines 0 "number 1
number 2
a b" compile_and_run_in_directory --cfg coroutines coroutine.alu
check coroutines_not_enabled 1 "coroutines are not enabled (use --cfg coroutines)" "$ALUMINAC" coroutine.alu
# (An exported static is there even if nothing uses it.)
cat > lib.alu <<'ALU'
#[export] static ONE: i32 = 1;
#[export] static ZEROS: [i32; 4];
#[export] static AT_START: i32 = libc::getpid();
ALU
cat > lib.c <<'C'
#include <stdio.h>
#include <unistd.h>
extern int ONE, ZEROS[4], AT_START;
int main() { printf("%d %d %d\n", ONE, ZEROS[3], AT_START == getpid()); }
C
compile_library() {
    "$ALUMINAC" lib.alu -O2 -c -o lib.o && cc lib.c lib.o -o lib && ./lib
}
check exported_statics 0 "1 0 1" compile_library
check link_error 1 "linking failed" "$ALUMINAC" hello.alu -o hello --link-args -lno_such_library

echo 'fn main() { let unused = 1; }' > warning.alu
cat > steps.alu <<'ALU'
fn count(n: i32) -> i32 { let i = 0; while i < n { i += 1; } i }
fn depth(n: i32) -> i32 { if n == 0 { 0 } else { 1 + depth(n - 1) } }
const COUNT: i32 = count(1000);
const DEPTH: i32 = depth(50);
fn main() { println!("{} {}", COUNT, DEPTH); }
ALU
compile_and_run_steps() {
    "$@" steps.alu -o steps && ./steps
}
check warning 0 "warning: unused variable" "$ALUMINAC" warning.alu -o warning
check allow_warnings 0 "" "$ALUMINAC" -Z allow-warnings warning.alu -o warning
if "$ALUMINAC" -Zallow-warnings warning.alu -o warning 2>&1 | grep -q warning; then
    echo "test allowed_warnings_not_shown ... FAIL"
    FAIL=$((FAIL + 1))
fi
check deny_warnings 1 "error: unused variable" "$ALUMINAC" -Z deny-warnings warning.alu
check environment_options 1 "error: unused variable" env ALUMINA_OPTIONS="deny-warnings" "$ALUMINAC" warning.alu
check const_eval_limits 0 "1000 50" compile_and_run_steps "$ALUMINAC"
check const_eval_max_iterations 1 "max iterations exceeded" "$ALUMINAC" -Z const-eval-max-iterations=100 steps.alu
check const_eval_max_depth 1 "max recursion depth exceeded" "$ALUMINAC" -Z const-eval-max-depth=10 steps.alu
check unknown_z_option 1 "unknown or invalid option \`nope\`" "$ALUMINAC" -Z nope steps.alu
check invalid_z_option 1 "unknown or invalid option \`const-eval-max-depth=x\`" "$ALUMINAC" -Z const-eval-max-depth=x steps.alu

# Panics in the library name the line of the code that uses it.
cat > panics.alu <<'ALU'
use std::collections::{HashMap, Vector};
fn main(args: &[&[u8]]) {
    let n = args.len() + 5;
    let array = [1, 2, 3];
    let slice: &[i32] = &array;
    let vector: Vector<i32> = Vector::new();
    let map: HashMap<i32, i32> = HashMap::new();
    switch args[1] {
        "array" => println!("{}", array[n]),
        "assign" => array[n] = 1,
        "slice" => println!("{}", slice[n]),
        "range" => println!("{}", slice[1..n].len()),
        "vector" => println!("{}", vector[n]),
        "unwrap" => println!("{}", map.get(&1).unwrap()),
        "expect" => println!("{}", map.get(&1).expect("no such key")),
        "result" => println!("{}", i32::parse("x").ok_or("bad").unwrap()),
        "insert" => vector.insert(n, 1),
        "remove" => println!("{}", vector.remove(n)),
        "choice" => println!("{}", std::random::thread_rng().choice(slice[..0])),
        "divide" => println!("{}", 10 / (n - 7)),
        "remainder" => { let x = 10u8; x %= (n - 7) as u8; }
        "function" => println!("{}", Option::none::<i32>().map(|x: i32| -> i32 { x }).unwrap()),
        "empty" => panic!("[{}]", args[2]),
        _ => { }
    }
}
use std::option::Option;
ALU
"$ALUMINAC" --debug panics.alu -o panics
echo 'fn main() { let x = 1; println!("{}", x / 0); }' > divides.alu
"$ALUMINAC" --debug divides.alu -o divides
check panic_array 134 "panics.alu:9:35: index out of bounds: the len is 3 but the index is 7" ./panics array
check panic_assign 134 "panics.alu:10:21: index out of bounds: the len is 3 but the index is 7" ./panics assign
check panic_slice 134 "panics.alu:11:35: index out of bounds: the len is 3 but the index is 7" ./panics slice
check panic_range 134 "panics.alu:12:35: index out of bounds: the len is 3 but the upper bound is 7" ./panics range
check panic_vector 134 "panics.alu:13:36: index out of bounds: the len is 0 but the index is 7" ./panics vector
check panic_unwrap 134 "panics.alu:14:36: called \`Option::unwrap()\` on a \`none\` value" ./panics unwrap
check panic_expect 134 "panics.alu:15:36: no such key" ./panics expect
check panic_result 134 "panics.alu:16:36: unwrap on an err value: bad" ./panics result
check panic_insert 134 "panics.alu:17:21: the index is greater than the length" ./panics insert
check panic_remove 134 "panics.alu:18:36: index out of bounds: the len is 0 but the index is 7" ./panics remove
check panic_choice 134 "panics.alu:19:36: cannot choose from an empty slice" ./panics choice
check panic_divide 134 "panics.alu:20:36: division by zero" ./panics divide
check panic_remainder 134 "panics.alu:21:40: division by zero" ./panics remainder
check panic_divide_literal 134 "division by zero" ./divides
check panic_function 134 "panics.alu:22:38: called" ./panics function
check panic_empty_string 134 "panics.alu:23:20: []" ./panics empty ""

# Directories: the files in them are modules named after their path.
mkdir -p tree/net/tls tree/.hidden tree/none empty
echo 'use net::http::get; use net::VERSION; fn main() { println!("{} {}", get(), VERSION); }' > tree/main.alu
echo 'const VERSION: i32 = 7;' > tree/net/mod.alu
echo 'use net::tls::key::KEY; fn get() -> i32 { KEY + 1 }' > tree/net/http.alu
echo 'const KEY: i32 = 41;' > tree/net/tls/key.alu
echo 'not a program' > tree/.hidden/main.alu
echo 'nor this' > tree/net/notes.txt
echo 'use lib::net::http::get; fn main() { println!("{}", get()); }' > uses_lib.alu
mkdir -p vendor/net && echo 'fn get() -> i32 { 5 }' > vendor/net/http.alu
compile_and_run_tree() { rm -f tree.out; "$ALUMINAC" "$@" -o tree.out && ./tree.out; }
check directory 0 "42 7" compile_and_run_tree tree
check directory_slash 0 "42 7" compile_and_run_tree tree/
check directory_dot 0 "42 7" compile_and_run_tree tree/.
check directory_in_module 0 "5" compile_and_run_tree lib=vendor uses_lib.alu
echo 'use my_mod::f; fn main() { println!("{}", f()); }' > dash.alu
echo 'fn f() -> i32 { 3 }' > my-mod.alu
check dash_in_name 0 "3" compile_and_run_tree dash.alu my-mod.alu
mkdir blank && : > blank/main.alu
check directory_blank_file 1 "the program has no \`main\` function" "$ALUMINAC" blank
check directory_empty 1 "no Alumina source files (\`.alu\`) found in \`empty\`" "$ALUMINAC" empty

# --check: nothing is written, and code that is not used is checked too.
cat > unused.alu <<'ALU'
protocol Named<Self> { fn name(self: &Self) -> &[u8]; fn shout(self: &Self) -> &[u8] { self.name() } }
fn generic<T>(t: T) -> i32 { t.missing() }
static UNUSED: i32 = "static";
fn unused(_x: i32) -> i32 { "function" }
fn main() {}
protocol Nested<Self> {
    fn id(self: &Self) -> i32;
    fn d(self: &Self) -> i32 {
        struct R { s: &Self }
        impl R { fn w(self: &R) -> i32 { fn dd(s: &Self) -> i32 { s.id() } dd(self.s) } }
        R { s: self }.w()
    }
}
ALU
rm -f a.out
check unused_code 0 "" "$ALUMINAC" unused.alu -o unused
check check_function 1 "unused.alu:4:29" "$ALUMINAC" --check unused.alu
check check_static 1 "unused.alu:3:22" "$ALUMINAC" --check unused.alu
check check_generic 1 "error: type mismatch: expected \`i32\`, found \`&[u8]\`" "$ALUMINAC" --check unused.alu
cat > in_generic.alu <<'ALU'
struct W<T> { inner: T }
impl W<T> {
    fn method(self: &W<T>) { fn helper(w: &W<T>) { w.inner.go(); } helper(self); }
}
fn outer<T>(x: T) { fn inner(x: T) { x.go(); } inner(x); }
fn main() {}
ALU
check check_in_generic 0 "" "$ALUMINAC" --check in_generic.alu
check check_no_errors 0 "" "$ALUMINAC" --check hello.alu
check check_no_main 0 "" "$ALUMINAC" --check no_main.alu
check check_no_output 1 "" test -e a.out

# Programs without errors have none with it either.
cat > checked.alu <<'ALU'
protocol Shape<Self> {
    fn area(self: &Self) -> f64;
    fn twice(self: &Self) -> f64 { fn helper(s: &Self) -> f64 { s.area() * 2.0 } helper(self) }
}
struct Square { a: f64 }
impl Square { mixin Shape<Square>; fn area(self: &Square) -> f64 { self.a * self.a } }
fn size(n: usize) -> usize { if n > 10 { fill() } else { n } }
fn fill() -> usize { let buf: [u8; size(4)]; buf.len() }
#[export] fn exported() -> i32 { 3 }
mod other { extern "C" fn exported() -> i32; }
fn declared() -> i32 { other::exported() + 1 }
const EVALUATED: i32 = exported() + 1;
fn main() { println!("{} {} {} {}", Square { a: 3.0 }.twice(), fill(), declared(), EVALUATED); }
ALU
check check_valid 0 "" "$ALUMINAC" --check checked.alu
check compile_valid 0 "18.0 4 4 4" sh -c '"$0" checked.alu -o checked && ./checked' "$ALUMINAC"
echo 'const PID: i32 = libc::getpid(); fn main() { println!("{}", PID); }' > constant.alu
check check_constant 1 "error: this expression is not evaluable at compile time" "$ALUMINAC" --check constant.alu

# --run: the program is run and removed.
cat > run.alu <<'ALU'
fn main(args: &[&[u8]]) -> i32 {
    println!("{}: {}", args.len() - 1, args[args.len() - 1]);
    if args.len() > 3 { panic!("too many"); }
    args.len() as i32
}
ALU
mkdir run_tmp
check run_arguments 3 "2: b c" env TMPDIR="$PWD/run_tmp" "$ALUMINAC" -g --run run.alu -- --help "b c"
check run_panic 134 "too many" env TMPDIR="$PWD/run_tmp" "$ALUMINAC" --run run.alu -- 1 2 3
check run_error 1 "cannot read" env TMPDIR="$PWD/run_tmp" "$ALUMINAC" --run missing.alu
check run_removed 0 "" rmdir run_tmp
check run_kept 0 "1: x" sh -c '"$0" --run run.alu -o kept -- x; ./kept x | grep x' "$ALUMINAC"
check run_object 1 "cannot be combined with an option that selects another output format" "$ALUMINAC" -c --run run.alu
check arguments_without_run 1 "program arguments require \`--run\`" "$ALUMINAC" run.alu -- x

# --diagnostics json: each error and warning on a line.
printf 'fn main() {\n    let a = "\\t\\"\";\n    f(\"ü\", missing);\n}\nfn f(_a: &[u8], _b: i32) {}\n' > json.alu
json_diagnostics() {
    "$ALUMINAC" --check --diagnostics json "$@" 2>&1 | python3 -c '
import json, sys; sys.stdin.reconfigure(errors="strict")
for line in sys.stdin:
    d = json.loads(line)
    print(d["level"], d["message"], *(d.get(k) for k in ("file", "line", "column", "end_line", "end_column", "lint")), len(d["related"]))'
}
check json_error 0 "error could not resolve the path \`missing\` json.alu 3 13 3 20 None" json_diagnostics json.alu
check json_no_place 0 "error cannot read \`missing.alu\`" json_diagnostics missing.alu
{ printf 'fn main() { let x = 1 a'; for _ in 1 2 3 4 5; do printf 'ééééééééé\351'; done; echo '; }'; } > invalid.alu
check json_invalid_text 0 "error syntax error" json_diagnostics invalid.alu
echo 'macro bad() { let _x: i32 = "a"; } fn main() { bad!(); }' > in_macro.alu
check json_macro 1 "in this expansion of \`bad!\`" "$ALUMINAC" --check --diagnostics json in_macro.alu
echo 'fn main() { let unused = 1; helper(); } fn helper() { std::compile_note!("hello"); }' > note.alu
check json_note 0 "note hello note.alu" json_diagnostics note.alu
check json_unknown_format 1 "expected \`text\` or \`json\`, found \`xml\`" "$ALUMINAC" --diagnostics xml hello.alu

# The options of the test runner.
cat > tests.alu <<'ALU'
#[cfg(test)]
mod tests {
    #[test] fn test_one() {}
    #[test] fn test_two() {}
}
ALU
check test_runner 0 "" "$ALUMINAC" --test tests.alu -o tests
check test_runner_all 0 "running 2 tests (0 filtered out)" ./tests
check test_runner_filter 0 "running 1 tests (1 filtered out)" ./tests --filter two
check test_runner_name 0 "running 1 tests (1 filtered out)" ./tests one
check test_runner_path 0 "running 1 tests (1 filtered out)" ./tests tests::test_one
check test_runner_unknown 1 "usage: ./tests" ./tests --unknown

# Debug builds say where a program failed.
cat > fails.alu <<'ALU'
struct Node { next: &Node, value: i32 }
mod inner {
    #[inline(never)] fn get<T>(_x: T, i: usize) -> i32 { let a = [1, 2]; a[i] }
}
// (Something is used after it is freed, and then an allocation fails.)
#[inline(never)] fn corrupt() -> i32 {
    let a = libc::malloc(3000) as &mut usize;
    let _ = libc::malloc(16);
    libc::free(a as &mut void);
    *a = 0x41414141000;
    *(a + 1) = 0x41414141000;
    for _ in 0..10 { let _ = libc::malloc(20000); }
    value(null)
}
fn* panics() -> std::runtime::Coroutine<i32> { yield 1; panic!("in a coroutine"); }
#[inline(never)] fn value(n: &Node) -> i32 { n.value }
#[inline(never)] fn deep(n: i32) -> i32 { let a: [i32; 100]; a[n as usize % 100] = n; deep(n + 1) + a[3] }
fn main(args: &[&[u8]]) {
    println!("{}", switch args[1] {
        "index" => inner::get(1u8, 7),
        "null" => value(null),
        "deep" => deep(0),
        "thread_malloc" => std::thread::spawn(|| -> i32 { corrupt() }).join(),
        "thread_coroutine" => {
            use std::panicking::{PanicInfo, catch_panic};
            let result = std::thread::spawn(|| -> Result<i32, PanicInfo> {
                catch_panic(|| -> i32 { let c = panics(); let _ = c.next(); let _ = c.next(); 1 })
            }).join();
            println!("panicked: {}", result.is_err());
            result.unwrap()
        }
        "thread_deep" => std::thread::spawn(|| -> i32 { deep(0) }).join(),
        "thread" => std::thread::spawn(|| -> i32 { value(null) }).join(),
        "sent" => libc::kill(libc::getpid(), libc::SIGSEGV),
        _ => 0
    });
}
ALU
"$ALUMINAC" --debug --cfg threading --cfg coroutines fails.alu -o fails
# (The shell writes about the signal, too.)
fails() { ./fails "$1" 2>&1; }
check backtrace 134 "> fails::inner::get<u8>" fails index
check backtrace_main 134 "> fails::main" fails index
check null_pointer 139 "null pointer dereference" fails null
check null_pointer_backtrace 139 "> fails::value" fails null
check null_pointer_thread 139 "> fails::value" fails thread
# (It must end, whichever way: this fails if it takes longer.)
check thread_malloc 0 "ended by a signal: True" python3 -c '
import subprocess
code = subprocess.run(["./fails", "thread_malloc"], capture_output=True, timeout=20).returncode
print("ended by a signal:", code < 0)'
check thread_coroutine 134 "panicked: true" fails thread_coroutine
check stack_overflow 139 "stack overflow: " fails deep
# (macOS has another signal for it in threads.)
check stack_overflow_thread "$([ "$(uname)" = Darwin ] && echo 138 || echo 139)" "stack overflow: " fails thread_deep
check stack_overflow_backtrace 139 "> fails::deep (" fails deep
cat > overflow_in_test.alu <<'ALU'
#[inline(never)] fn deep(n: i32) -> i32 { let a: [i32; 50]; a[n as usize % 50] = n; deep(n + 1) + a[1] }
#[test] fn test_deep() { assert_eq!(deep(0), 0); }
ALU
"$ALUMINAC" --debug --test overflow_in_test.alu -o overflow_in_test
check stack_overflow_test 1 "stack overflow: " ./overflow_in_test

# While the panic hook runs, neither the hook nor another thread can end the program without the message.
cat > hook.alu <<'ALU'
use std::panicking::{PanicInfo, set_hook};
use std::sync::{Atomic, Ordering};
use std::thread::{sleep, spawn};
use std::time::Duration;

static IN_HOOK: Atomic<bool>;
fn wait_for_hook() { while !IN_HOOK.load(Ordering::Acquire) { sleep(Duration::from_millis(1)); } }
fn value(p: &i32) -> i32 { *p }
fn slow(_info: &PanicInfo) {
    IN_HOOK.store(true, Ordering::Release);
    sleep(Duration::from_millis(300));
    eprintln!("hook is over");
}
fn main(args: &[&[u8]]) {
    set_hook(slow);
    switch args[1] {
        "return" => {
            spawn(|| { panic!("the reason"); }).detach();
            wait_for_hook();
        }
        "crash" => {
            for _ in 0..2 {
                spawn(|| { wait_for_hook(); println!("{}", value(null)); }).detach();
            }
            panic!("the reason");
        }
        "crash_in_hook" => {
            set_hook(|_info: &PanicInfo| { println!("{}", value(null)); });
            panic!("the reason");
        }
        _ => {}
    }
}
ALU
"$ALUMINAC" --debug --cfg threading hook.alu -o hook
hook() { ./hook "$1" 2>&1 | tr '\n' ' '; return "${PIPESTATUS[0]}"; }
check hook_main_returns 134 "hook is over panic at hook.alu:18:24: the reason" hook return
check hook_threads_crash 134 "hook is over panic at hook.alu:25:13: the reason" hook crash
check hook_crashes 139 ": the reason invalid memory access: null pointer dereference" hook crash_in_hook

# `Once` in a program without threads.
cat > once.alu <<'ALU'
use std::panicking::catch_panic;
use std::sync::Once;
static FIRST: Once;
static SECOND: Once;
fn main() {
    for _ in 0..2 { FIRST.call_once(|| { println!("once"); }); }
    println!("{}", FIRST.is_completed());
    for _ in 0..2 {
        println!("{}", catch_panic(|| { SECOND.call_once(|| { panic!("oh no"); }); }).unwrap_err().message());
    }
}
ALU
check once_without_threads 0 "once
true
oh no
\`Once::call_once\` called recursively, or after its closure panicked" "$ALUMINAC" --run once.alu

# An object file next to the program is left alone.
echo 'int answer(void) { return 42; }' > answer.c
cc -c answer.c -o answer.o
echo 'extern "C" fn answer() -> i32; fn main() { println!("{}", answer()); }' > uses_object.alu
echo 'struct json {}' > json.alu
echo 'use json::json; fn main() { let _j: json; }' > uses_json.alu
cat > error_at_lint.alu <<'ALU'
#![allow(unnecessary_cast, index_out_of_bounds)]
const TABLE: [i32; 2] = [1, 2];
const LAST: i32 = TABLE[2] as i32;
fn main() { println!("{}", LAST); }
ALU
check error_at_allowed_lint 1 "not evaluable at compile time" "$ALUMINAC" --check error_at_lint.alu
check error_without_warnings 1 "not evaluable at compile time" "$ALUMINAC" --check -Z allow-warnings error_at_lint.alu
echo 'struct json {} struct other {}' > json.alu
echo 'use json::{json, other}; fn main() { let _j: json; let _o: other; }' > uses_both.alu
check import_next_to_same_name 1 'use an absolute path: `use ::json::other;`' "$ALUMINAC" --check uses_both.alu json.alu
check import_of_same_name 1 'use an absolute path: `use ::json::json;`' "$ALUMINAC" --check uses_json.alu json.alu
check object_file_of_same_name 0 "42" bash -c "'$ALUMINAC' uses_object.alu --link-args answer.o -o answer && ./answer && ls answer.o"
check no_object_file_left 1 "" bash -c 'ls | grep "aluminac\.o"'

check sent_signal 139 "" fails sent
"$ALUMINAC" --debug --cfg threading --cfg coroutines --cfg no_backtrace fails.alu -o fails
check no_backtrace 134 "index is 7" fails index
if ./fails index 2>&1 | grep -q "stack backtrace"; then echo "no_backtrace: there is one"; FAIL=$((FAIL + 1)); fi

# With optimization, nothing is left of the `Option`s of a chain of iterators
# (see `is_split` in fn_codegen.alu).
cat > chain.alu <<'EOF'
#[export]
fn chain(n: u64) -> u64 {
    (0u64..n).filter(|x: u64| -> bool { x % 3 == 0 }).map(|x: u64| -> u64 { x * x }).sum()
}
fn main() { println!("{}", chain(10)); }
EOF
"$ALUMINAC" -O2 --emit-llvm chain.alu -o chain.ll
check optimized_iterators 0 "0 structs" bash -c "echo \$(sed -n '/define.*@chain/,/^}/p' chain.ll | grep -c 'insertvalue\|extractvalue') structs"
check optimized_result 0 "126" "$ALUMINAC" -O2 --run chain.alu

# The same program is compiled to the same code each time.
cat > type_ids.alu <<'ALU'
use std::fmt::debug;
fn main() { println!("{} {}", std::typing::Type::new::<(i32, bool)>().id(), debug(&[1, 2])); }
ALU
"$ALUMINAC" --emit-llvm type_ids.alu -o type_ids1.ll
"$ALUMINAC" --emit-llvm type_ids.alu -o type_ids2.ll
check reproducible 0 "" cmp type_ids1.ll type_ids2.ll

# What LLVM is told about the alignment of a place in a packed struct (it may
# use instructions that fail for unaligned addresses).
cat > packed.alu <<'ALU'
struct Big { a: u128, b: [u8; 100] }
#[packed] struct P { c: u8, big: Big, z: u8 }
#[packed(2)] struct Q { c: u8, a: [u64; 2] }
#[export] fn copy_big(p: &mut P, big: &Big) { p.big = *big; }
#[export] fn read_big(p: &P) -> u128 { p.big.a }
#[export] fn set_word(q: &mut Q) { q.a[1] = 3; }
#[packed] struct R { c: u8, a: [u128; 4] }
#[export] fn xor_words(r: &mut R, i: usize) { r.a[i] ^= r.a[1]; }
fn main() {}
ALU
"$ALUMINAC" --emit-llvm packed.alu -o packed.ll
check packed_copy 0 "" grep -Eq "mem(move|cpy).*\(ptr align 1 .*, ptr align 16 .*, i64 128" packed.ll
check packed_read 0 "" grep -q "load i128, ptr .*, align 1$" packed.ll
check packed_store 0 "" grep -q "store i64 3, ptr .*, align 2$" packed.ll
# Statics with addresses are constants, where possible.
cat > addresses.alu <<'ALU'
struct Data { base: &i32, size: usize }
static VALUES: [i32; 4] = [1, 2, 3, 4];
#[export] static DATA: Data = Data { base: &VALUES as &i32 + 1, size: 4 * 4 };
#[export] static ADDRESS: (usize, i32) = (&VALUES as &void as usize, 3);
fn main() {}
ALU
"$ALUMINAC" --no-sysroot --emit-llvm addresses.alu -o addresses.ll
check static_addresses 1 "" grep "global_ctors\|zeroinitializer" addresses.ll

# A compiler fence is not an instruction.
cat > fences.alu <<'ALU'
use std::sync::{Ordering, compiler_fence, fence};
#[export] fn for_compiler() { compiler_fence(Ordering::SeqCst); }
#[export] fn for_all() { fence(Ordering::SeqCst); }
fn main() {}
ALU
"$ALUMINAC" -O2 --emit-llvm fences.alu -o fences.ll
check compiler_fence 0 '  fence syncscope("singlethread") seq_cst' grep "fence syncscope" fences.ll
check fence 0 '  fence seq_cst' grep "fence seq_cst" fences.ll

# Volatile loads and stores are neither removed nor split, and a static whose
# initializer has one is initialized at startup.
cat > volatile.alu <<'ALU'
use std::intrinsics::volatile;
use std::mem::{read_volatile, write_volatile};

struct Big { values: [i64; 8] }
union Register { word: u32, bytes: [u8; 4] }
struct Device { status: i32, data: [i16; 4] }

static AT_STARTUP: i32 = value();
fn value() -> i32 { let x = 1; read_volatile(&x) }

#[export] fn load_scalar(p: &i32) { p.read_volatile(); p.read_volatile(); }
#[export] fn store_scalar(p: &mut i32) { p.write_volatile(1); p.write_volatile(1); }
#[export] fn load_union(p: &Register) -> u32 { p.read_volatile().word }
#[export] fn store_union(p: &mut Register) { p.write_volatile(Register { word: 1 }); }
#[export] fn load_big(p: &Big) -> Big { p.read_volatile() }
#[export] fn store_big(p: &mut Big, value: &Big) { p.write_volatile(*value); }
#[export] fn load_unit(p: &mut ()) { p.read_volatile(); p.write_volatile(()); }
#[export] fn add_to_scalar(p: &mut i32) { *volatile(p) += 1; }
#[export] fn load_field(p: &Device) -> i32 { (*volatile(p)).status }
#[export] fn store_element(p: &mut Device, i: usize) { (*volatile(p)).data[i] = 1; }
#[export] fn branch() -> i32 { if value() == 1 { 10 } else { 20 } }
fn main() { println!("{}", AT_STARTUP); }
ALU
# volatile_accesses <file> <function>: the volatile accesses in it, on one line
volatile_accesses() {
    echo "[$(sed -n "/^define .*@$2(/,/^}/p" "$1" | grep -oE "(load|store) volatile [a-z0-9]+|llvm\.memcpy.*i64 64, i1 true" \
        | sed "s/llvm.*/memcpy/" | tr '\n' ';')]"
}
for options in -O0 -O2; do
    "$ALUMINAC" $options --emit-llvm volatile.alu -o volatile.ll
    while IFS=: read -r function expected; do
        check "volatile_$function$options" 0 "[$expected]" volatile_accesses volatile.ll "$function"
    done <<'EXPECTED'
load_scalar:load volatile i32;load volatile i32;
store_scalar:store volatile i32;store volatile i32;
load_union:load volatile i32;
store_union:store volatile i32;
load_big:memcpy;
store_big:memcpy;
load_unit:
add_to_scalar:load volatile i32;store volatile i32;
load_field:load volatile i32;
store_element:store volatile i16;
EXPECTED
    check "volatile_static$options" 0 "llvm.global_ctors" grep "llvm.global_ctors" volatile.ll
done
check volatile_branch 0 "[load volatile i32;]" volatile_accesses volatile.ll branch

# Static initializers are in the section that all linkers support.
cat > constructors.alu <<'ALU'
static PROCESS: i32 = libc::getpid();
fn main() { println!("{}", PROCESS); }
ALU
for arch in x86_64 aarch64; do
    for options in -O0 -O2; do
        "$ALUMINAC" $options constructors.alu --target $arch-linux-gnu -S -o constructors.s
        check "init_array_$arch$options" 0 ".init_array.101" grep "\.section.*\.init_array" constructors.s
        check "no_ctors_$arch$options" 1 "" grep "\.ctors" constructors.s
    done
done

# Linking for other platforms: the C compiler is one that supports them, and
# is given the target the way it expects.
mkdir cross no_tools
echo 'fn main() {}' > hello_c.alu
for tool in zig x86_64-linux-gnu-gcc; do
    printf '#!/bin/sh\necho "$(basename "$0") $*"\n' > cross/$tool
    chmod +x cross/$tool
done
case "$(uname -s)-$(uname -m)" in
    Linux-x86_64) ;;
    *) check cross_gcc 0 "x86_64-linux-gnu-gcc -o linked linked.aluminac.o -lm" env -u CC PATH="$PWD/cross:$PATH" "$ALUMINAC" hello.alu --target x86_64-linux-gnu -o linked ;;
esac
check cross_zig 0 "zig cc --target=wasm32-wasi -o linked" env -u CC PATH="$PWD/cross:$PATH" "$ALUMINAC" hello.alu --target wasm32-wasip1 -o linked
check cross_cc_zig 0 "zig cc --target=x86_64-freebsd -o linked" env CC="$PWD/cross/zig cc" "$ALUMINAC" hello_c.alu --no-sysroot --target x86_64-unknown-freebsd -o linked
check cross_no_compiler 1 "To link programs for \`wasm32-unknown-wasip1\`, install Zig" env -u CC PATH="$PWD/no_tools" "$ALUMINAC" hello.alu --target wasm32-wasip1 -o linked

# On macOS, programs are for 14.4 or newer.
if [ "$(uname)" = Darwin ]; then
    deployment_target() { MACOSX_DEPLOYMENT_TARGET=$1 "$ALUMINAC" hello.alu -o for_version "${@:2}" && vtool -show-build for_version; }
    check deployment_target_older 0 "minos 14.4" deployment_target 13.0
    check deployment_target_newer 0 "minos 15.0" deployment_target 15.0
    check deployment_target_kernel 0 "minos 15.0" deployment_target 13.0 --target arm64-apple-darwin24.1.0
fi

check packed_compound 1 "" grep -q "i128.*, align 16$" packed.ll

if [ "$FAIL" -ne 0 ]; then
    echo "$FAIL failed"
    exit 1
fi
echo "all passed"
