#!/bin/sh
# Tries install.sh with release archives (made by `make dist`) in a directory,
# laid out as GitHub's releases are, and the compiler that it installs:
#
#   ./tests/install.sh build/dist
#
# Installs a C compiler if there is none (in the containers of
# .github/workflows/release.yml); everything else goes to a temporary directory.

set -eu

archives="$(cd "$1" && pwd)"
repository="$(cd "$(dirname "$0")/.." && pwd)"
dir="$(mktemp -d)"
trap 'rm -rf "$dir"' EXIT
export HOME="$dir/home"
mkdir -p "$HOME"
unset ALUMINA_SYSROOT ALUMINA_VERSION ALUMINA_HOME ALUMINA_BIN

if ! command -v cc >/dev/null || ! command -v curl >/dev/null; then
    if command -v apt-get >/dev/null; then
        apt-get update -qq
        apt-get install -y -qq --no-install-recommends gcc libc6-dev curl ca-certificates >/dev/null
    elif command -v apk >/dev/null; then
        apk add --quiet gcc musl-dev curl
    else
        dnf install -y -q gcc curl
    fi
fi

version="$(ls "$archives" | sed -e 's/^aluminac-//' -e 's/-x86_64-.*//' -e 's/-aarch64-.*//' | head -n 1)"
releases="$dir/repository/releases"
mkdir -p "$releases/latest/download" "$releases/download"
echo "$version" > "$releases/latest/download/VERSION"
ln -s "$archives" "$releases/download/v$version"
export ALUMINA_REPOSITORY="file://$dir/repository"

expect() {
    if [ "$2" != "$3" ]; then
        echo "$1: expected \`$3\`, got \`$2\`" >&2
        exit 1
    fi
}

# Twice: the second time over the first. Other files there are left alone.
mkdir -p "$HOME/.alumina/bin"
echo "mine" > "$HOME/.alumina/bin/other"
sh "$repository/install.sh"
sh "$repository/install.sh"
expect "another file" "$(cat "$HOME/.alumina/bin/other")" "mine"

PATH="$HOME/.local/bin:$PATH"
expect "version" "$(aluminac --version | head -n 1)" "aluminac $version"

cd "$dir"
cat > hello.alu <<'ALU'
use std::collections::HashMap;

fn main() {
    let words: HashMap<&[u8], i32> = HashMap::new();
    defer words.free();
    words.insert("answer", 42);
    println!("Hello, world! {}", words.get(&"answer").unwrap());
}
ALU
for options in "" "-O3" "-g --debug" "--cfg threading --link-args -lpthread"; do
    # shellcheck disable=SC2086
    aluminac $options hello.alu -o hello
    expect "program ($options)" "$(./hello)" "Hello, world! 42"
done

# Relative directories, with links to absolute paths.
ALUMINA_HOME=relative ALUMINA_BIN=relative/links sh "$repository/install.sh"
(cd / && expect "relative directories" "$("$dir/relative/links/aluminac" --version | head -n 1)" "aluminac $version")

# A directory for the links that is the installation's own, by another name.
mkdir -p "$dir/linked/links"
ln -s links "$dir/linked/bin"
ALUMINA_HOME="$dir/linked" ALUMINA_BIN="$dir/linked/links" sh "$repository/install.sh"
expect "linked directories" "$("$dir/linked/bin/aluminac" --version | head -n 1)" "aluminac $version"

# Checks that the last installation failed with an error that contains $1.
expect_error() {
    if ! grep -q "$1" "$dir/errors"; then
        echo "expected the error \`$1\`, got:" >&2
        cat "$dir/errors" >&2
        exit 1
    fi
}

# Another program of the name is not replaced.
mkdir "$dir/bin"
echo "mine" > "$dir/bin/aluminac"
if ALUMINA_BIN="$dir/bin" sh "$repository/install.sh" 2> "$dir/errors"; then
    echo "another program was replaced" >&2
    exit 1
fi
expect_error "already exists and is not a symbolic link"
expect "another program" "$(cat "$dir/bin/aluminac")" "mine"

# An archive is not installed if its checksum is wrong, or if the checksum file
# is malformed or empty.
mkdir "$releases/download/v0.0.0"
for checksum in wrong malformed empty; do
    for archive in "$archives"/*.tar.gz; do
        name="aluminac-0.0.0-$(basename "$archive" | sed "s/^aluminac-$version-//")"
        cp "$archive" "$releases/download/v0.0.0/$name"
        case $checksum in
            wrong) echo "$(printf '%064d' 0)  $name" ;;
            malformed) echo "<html>Not found</html>" ;;
            empty) ;;
        esac > "$releases/download/v0.0.0/$name.sha256"
    done
    if ALUMINA_VERSION=0.0.0 sh "$repository/install.sh" 2> "$dir/errors"; then
        echo "an archive with a checksum file that is $checksum was installed" >&2
        exit 1
    fi
    expect_error "checksum mismatch"
done
expect "version" "$(aluminac --version | head -n 1)" "aluminac $version"
expect "temporary files" "$(ls -A "$HOME/.alumina")" "$(printf 'bin\nshare')"

echo "The release works."
