#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
OUTPUT_DIR="$REPO_ROOT/sysroot/libc"

# The generator uses rustc's own crates, which change with every nightly, and the bindings change
# with Rust's, so both are pinned. To update them, change these, and look at the differences:
# `make test-std check-sysroot`.
TOOLCHAIN=${TOOLCHAIN:-nightly-2026-12-21}
LIBC_REVISION=${LIBC_REVISION:-8cfcf026be955556a0419ed2be4dc739740591be}

TARGETS=(
    aarch64-apple-darwin
    aarch64-linux-android
    aarch64-unknown-linux-gnu
    aarch64-unknown-linux-musl
    riscv64gc-unknown-linux-gnu
    riscv64gc-unknown-linux-musl
    wasm32-wasip1
    x86_64-apple-darwin
    x86_64-unknown-linux-gnu
    x86_64-unknown-linux-musl
)

LIBC_DIR=$(mktemp -d)
trap 'rm -rf "$LIBC_DIR"' EXIT

echo "Getting the libc crate..."
git -C "$LIBC_DIR" init -q
git -C "$LIBC_DIR" fetch -q --depth 1 https://github.com/rust-lang/libc.git "$LIBC_REVISION"
git -C "$LIBC_DIR" checkout -q FETCH_HEAD

echo "Installing the toolchain..."
rustup toolchain install "$TOOLCHAIN" --profile minimal -c rustc-dev -c llvm-tools
rustup +"$TOOLCHAIN" target add "${TARGETS[@]}"

echo "Building libc-bindgen..."
cargo +"$TOOLCHAIN" build --manifest-path "$SCRIPT_DIR/Cargo.toml"

TARGET_ARGS=()
for target in "${TARGETS[@]}"; do
    TARGET_ARGS+=(--target "$target")
done

echo "Generating bindings..."
cargo +"$TOOLCHAIN" run --manifest-path "$SCRIPT_DIR/Cargo.toml" -- \
    "${TARGET_ARGS[@]}" \
    -o "$OUTPUT_DIR" \
    "$LIBC_DIR/src/lib.rs"

echo "Done. Generated bindings in $OUTPUT_DIR"
