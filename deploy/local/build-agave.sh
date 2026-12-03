#!/bin/sh
# Builds the Agave binaries the local cluster needs, from Agave's source, out of tree.
#
#   git clone --depth 1 --branch v4.3.2 https://github.com/anza-xyz/agave agave-4.3.2
#   AGAVE_SRC=$PWD/agave-4.3.2 TARGET=$PWD/agave-target deploy/local/build-agave.sh
#
# then AGAVE=$TARGET/release for cluster.sh. About 25 minutes on three cores; the target directory
# grows to some 20 GB, so put it where there is room. Agave publishes no Linux binaries for arm64,
# which is why this builds them. Needs: Rust (Agave's rust-toolchain.toml picks the version), clang,
# protobuf-compiler, libssl-dev, libudev-dev, zlib1g-dev, pkg-config, cmake.
set -eu
: "${AGAVE_SRC:?set AGAVE_SRC to Agave's source}"
: "${TARGET:?set TARGET to the cargo target directory}"
JOBS=${JOBS:-3}
cd "$AGAVE_SRC"
export CARGO_TARGET_DIR="$TARGET"
nice -n 10 cargo build --locked --release -j "$JOBS" \
  --bin agave-validator --bin solana-genesis --bin solana-keygen --bin solana
# optional: Agave's own account of a bank (agave-ledger-tool verify --write-bank-file), to find which
# account a bank hash that differs comes from
if [ "${LEDGER_TOOL:-0}" = 1 ]; then
  nice -n 10 cargo build --locked --release -j "$JOBS" -p agave-ledger-tool
fi
ls -la "$TARGET/release/agave-validator" "$TARGET/release/solana-genesis"
