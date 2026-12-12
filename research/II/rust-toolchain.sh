#!/usr/bin/env bash
# Optional isolated compiler for the finite census. No Cargo registry needed.
set -euo pipefail
dest=${1:?supply an absolute installation directory}
[[ "$dest" = /* ]]
mkdir -p "$dest"
cd "$dest"
for pkg in rustc rust-std; do
    if test "$pkg" = rustc; then
        digest=48c2a42de9e92fcae8c24568f5fe40d5734696a6f80e83cc6d46eef1a78f13c9
    else
        digest=663f4ab7945b392d5e5294dec1b050a66820a20e86f084ec37eeb0f2f7ff5569
    fi
    base=$pkg-1.90.0-x86_64-unknown-linux-gnu
    curl -fsSL --retry 2 --max-time 240 "https://static.rust-lang.org/dist/2025-09-18/$base.tar.xz" -o "$base.tar.xz"
    echo "$digest  $base.tar.xz" | sha256sum -c -
    tar -xJf "$base.tar.xz"
    "$base/install.sh" --prefix="$dest/local" --disable-ldconfig
done
local/bin/rustc --version
