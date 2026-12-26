#!/bin/sh
# Installs aluminac, the Alumina compiler, from its latest release:
#
#   curl -fsSL https://raw.githubusercontent.com/alumina-lang/alumina/master/install.sh | sh
#
# into ~/.alumina (or $ALUMINA_HOME), with links in ~/.local/bin (or
# $ALUMINA_BIN). ALUMINA_VERSION=<version> installs that version. To uninstall:
#
#   rm -r ~/.alumina ~/.local/bin/aluminac ~/.local/bin/alumina-lldb

set -eu
unset CDPATH

REPOSITORY="${ALUMINA_REPOSITORY:-https://github.com/alumina-lang/alumina}"
HOME_DIR="${ALUMINA_HOME:-$HOME/.alumina}"
BIN_DIR="${ALUMINA_BIN:-$HOME/.local/bin}"

fail() {
    echo "error: $*" >&2
    exit 1
}

download() {
    if command -v curl >/dev/null 2>&1; then
        curl -fsSL -o "$2" "$1"
    elif command -v wget >/dev/null 2>&1; then
        wget -q -O "$2" "$1"
    else
        fail "curl or wget is needed"
    fi
}

main() {
    build_it="build aluminac from source instead: $REPOSITORY#building-from-source"

    case "$(uname -s)-$(uname -m)" in
        Darwin-arm64) platform=aarch64-macos ;;
        Linux-x86_64 | Linux-amd64) platform=x86_64-linux ;;
        Linux-aarch64 | Linux-arm64) platform=aarch64-linux ;;
        *) fail "there are no releases for $(uname -s) on $(uname -m); $build_it" ;;
    esac
    if [ "$(uname -s)" = Linux ] && ldd --version 2>&1 | grep -qi musl; then
        fail "the releases for Linux need glibc, not musl; $build_it"
    fi

    mkdir -p "$HOME_DIR/bin" "$HOME_DIR/share" "$BIN_DIR"
    HOME_DIR="$(cd "$HOME_DIR" && pwd)"
    BIN_DIR="$(cd "$BIN_DIR" && pwd)"
    # (Whether there are links to make, from one directory to the other.)
    links=yes
    if [ "$(cd "$BIN_DIR" && pwd -P)" = "$(cd "$HOME_DIR/bin" && pwd -P)" ]; then
        links=no
    fi
    for program in aluminac alumina-lldb; do
        # (Links are replaced, and what is in the directory of the installation.)
        if [ $links = yes ] && [ -e "$BIN_DIR/$program" ] && [ ! -L "$BIN_DIR/$program" ]; then
            fail "there is another $BIN_DIR/$program; remove it, or set ALUMINA_BIN to another directory"
        elif [ -d "$HOME_DIR/bin/$program" ]; then
            fail "$HOME_DIR/bin/$program is a directory; set ALUMINA_HOME to another directory"
        fi
    done

    # (In the same file system, so that replacing an installation cannot fail
    # halfway for lack of space.)
    tmp="$(mktemp -d "$HOME_DIR/.install.XXXXXX")"
    trap 'rm -rf "$tmp"' EXIT
    trap 'exit 1' HUP INT TERM

    # A release has a file with its version, so that the latest can be found.
    if [ -n "${ALUMINA_VERSION:-}" ]; then
        version="${ALUMINA_VERSION#v}"
    else
        download "$REPOSITORY/releases/latest/download/VERSION" "$tmp/VERSION" ||
            fail "cannot find the latest release at $REPOSITORY/releases; $build_it"
        version="$(cat "$tmp/VERSION")"
    fi

    name="aluminac-$version-$platform"
    url="$REPOSITORY/releases/download/v$version/$name.tar.gz"
    echo "Downloading $url"
    download "$url" "$tmp/$name.tar.gz" || fail "cannot download $url"
    download "$url.sha256" "$tmp/$name.tar.gz.sha256" || fail "cannot download $url.sha256"

    if command -v sha256sum >/dev/null 2>&1; then
        (cd "$tmp" && sha256sum -c "$name.tar.gz.sha256" >/dev/null) || fail "the checksum does not match"
    else
        (cd "$tmp" && shasum -a 256 -c "$name.tar.gz.sha256" >/dev/null) || fail "the checksum does not match"
    fi

    tar -xzf "$tmp/$name.tar.gz" -C "$tmp"
    "$tmp/$name/bin/aluminac" --version >/dev/null || fail "aluminac does not run on this system; $build_it"

    # (Only what is aluminac's is replaced: the directories may have other
    # things in them, e.g. with ALUMINA_HOME=/usr/local.)
    mkdir "$tmp/old"
    trap '' HUP INT TERM
    for directory in alumina aluminac; do
        if [ -e "$HOME_DIR/share/$directory" ]; then
            mv "$HOME_DIR/share/$directory" "$tmp/old/"
        fi
        mv "$tmp/$name/share/$directory" "$HOME_DIR/share/"
    done
    for program in aluminac alumina-lldb; do
        mv -f "$tmp/$name/bin/$program" "$HOME_DIR/bin/$program"
        if [ $links = yes ]; then
            rm -f "$BIN_DIR/$program"
            ln -s "$HOME_DIR/bin/$program" "$BIN_DIR/$program"
        fi
    done

    echo "Installed aluminac $version in $HOME_DIR"
    if ! command -v cc >/dev/null 2>&1; then
        echo "aluminac links programs with a C compiler (cc), which is not installed:"
        if [ "$(uname -s)" = Darwin ]; then
            echo "  xcode-select --install"
        else
            echo "  e.g. apt install gcc libc6-dev, or dnf install gcc"
        fi
    fi
    case ":$PATH:" in
        *":$BIN_DIR:"*) ;;
        *) echo "Add it to your PATH: export PATH=\"$BIN_DIR:\$PATH\"" ;;
    esac
}

main
