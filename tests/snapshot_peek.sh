#!/bin/sh
# `leansol snapshot --peek`: what it says of an archive it cannot read the manifest of. Each case both ways:
# unpacked in a process of its own, and in the one that reads the tar (--one-process).
#
#   tests/snapshot_peek.sh      (needs build/leansol and python3)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
W=build/tests/peek
mkdir -p $W
FULL=tests/snapshots/snapshot-1200-9r67SHZcBSFAZhBiAw2cgPsB5TsArx9nHqasU2regDhs.tar.zst
I736=tests/snapshots/incremental/incremental-snapshot-520-736-CbgZFJQGyeq8FpEcARXCN6Fh4aRi7s57jKdobkUUZt3B.tar.zst
pass=0
fail=0
# check NAME WANT_EXIT PATTERN ARGS...: `leansol snapshot ARGS` must exit WANT_EXIT and print a line matching
# PATTERN, both ways
check() {
  name=$1; want=$2; pattern=$3; shift 3
  for mode in "" --one-process; do
    $B snapshot $mode "$@" --nodes 127.0.0.1:9 > $W/out.txt 2>&1
    code=$?
    if [ -n "${check_version_order:-}" ] && grep -q '^slot .* · block height ' "$W/out.txt"; then
      echo "FAIL  $check_version_order (${mode:-default}) reported a manifest before its version was known"
      fail=$((fail + 1))
    fi
    if [ $code -eq "$want" ] && grep -qE -- "$pattern" $W/out.txt; then
      pass=$((pass + 1))
    else
      echo "FAIL  $name $mode (exit $code, wanted $want and /$pattern/)"; tail -3 $W/out.txt; fail=$((fail + 1))
    fi
  done
}

check "a whole archive" 0 "^result       manifest read" --file $FULL --peek
# a hash insisted on that the manifest's lattice hash does not give fails, as the load does (it said so and exited
# 0, and called the hash given the archive's name); so does an archive named after another hash
check "another hash expected" 1 "^result       INVALID: this is not the snapshot expected" --file $FULL --peek \
  --expect 11111111111111111111111111111111
check "  said so" 1 "≠ the hash expected \(11111111111111111111111111111111\)" --file $FULL --peek \
  --expect 11111111111111111111111111111111
cp $FULL $W/archive.tar.zst
check "its own hash expected, of an archive named otherwise" 0 "= the hash expected$" --file $W/archive.tar.zst --peek \
  --expect 9r67SHZcBSFAZhBiAw2cgPsB5TsArx9nHqasU2regDhs
cp $FULL $W/snapshot-1200-11111111111111111111111111111111.tar.zst
check "named after another hash" 1 "≠ the hash the snapshot is named after" \
  --file $W/snapshot-1200-11111111111111111111111111111111.tar.zst --peek
# (each manifest starts past the first 1,000 bytes of the archive; of the incremental, within its first 20,000,
# so that much is enough to peek at it)
head -c 1000 $FULL > $W/snapshot-1200-9r67SHZcBSFAZhBiAw2cgPsB5TsArx9nHqasU2regDhs.tar.zst
check "cut short at 1,000 bytes" 1 "^result       FAILED: the archive ends early" \
  --file $W/snapshot-1200-9r67SHZcBSFAZhBiAw2cgPsB5TsArx9nHqasU2regDhs.tar.zst --peek
head -c 1000 $I736 > $W/incremental-snapshot-520-736-CbgZFJQGyeq8FpEcARXCN6Fh4aRi7s57jKdobkUUZt3B.tar.zst
check "an incremental cut short" 1 "^result       FAILED: the archive ends early" \
  --incremental-file $W/incremental-snapshot-520-736-CbgZFJQGyeq8FpEcARXCN6Fh4aRi7s57jKdobkUUZt3B.tar.zst --peek
head -c 20000 $I736 > $W/incremental-snapshot-520-736-CbgZFJQGyeq8FpEcARXCN6Fh4aRi7s57jKdobkUUZt3B.tar.zst
check "an incremental cut after its manifest" 0 "^result       manifest read" \
  --incremental-file $W/incremental-snapshot-520-736-CbgZFJQGyeq8FpEcARXCN6Fh4aRi7s57jKdobkUUZt3B.tar.zst --peek
check "nothing at all" 1 "^result       FAILED: the archive ends early" --file /dev/null --peek

# a tar that ends with no manifest in it: the version file and the tar's end, in Zstandard raw blocks
python3 - $W/snapshot-1-11111111111111111111111111111111.tar.zst <<'EOF'
import io, sys, tarfile
tar = io.BytesIO()
with tarfile.open(fileobj=tar, mode="w", format=tarfile.USTAR_FORMAT) as t:
    info = tarfile.TarInfo("version"); info.size = 5
    t.addfile(info, io.BytesIO(b"1.2.0"))
body = tar.getvalue()
# frame: magic, no checksum or content size, a window of 128 KiB; raw blocks (kind 0) of up to 128 KiB
out = bytearray(b"\x28\xb5\x2f\xfd\x00\x38")
for at in range(0, len(body), 131072):
    piece = body[at:at + 131072]
    last = at + 131072 >= len(body)
    out += ((len(piece) << 3) | last).to_bytes(3, "little") + piece
open(sys.argv[1], "wb").write(out)
EOF
check "a tar with no manifest" 1 "^result       FAILED: the archive has no manifest" \
  --file $W/snapshot-1-11111111111111111111111111111111.tar.zst --peek
# (loaded, not peeked at, it was never taken for good: there is nothing to check the accounts against)
check "a tar with no manifest, loaded" 1 "^result       INVALID: the manifest records no lattice hash" \
  --file $W/snapshot-1-11111111111111111111111111111111.tar.zst --accounts $W/store --workers 2 --replace

# the archive of slot 444 with its version file taken out, nothing else changed: the format it is in is not
# known, and Agave loads no archive without one (it was peeked at, and loaded, verified and stored)
NOVERSION=tests/snapshots/no-version/snapshot-444-CFJEVKJdfZAFvBh57ZeCE3KD8LvuWbL753ScyFwGvvio.tar.zst
check_version_order=peek check "an archive with no version file" 1 "^result       FAILED: the archive has no version file" --file $NOVERSION --peek
check_version_order=load check "an archive with no version file, loaded" 1 "^result       FAILED: the archive has no version file" \
  --file $NOVERSION --accounts $W/store --workers 2 --replace

# The slot-444 fixture without a version still has its original manifest and accounts. Append
# just its version member at the end, preserving the manifest, archive name and snapshot hash.
LATE=$W/${NOVERSION##*/}
zstd -qdf "$NOVERSION" -o "$W/late-version.tar" || exit 1
python3 - "$W/late-version.tar" <<'PYTHON' || exit 1
import io, sys, tarfile
with tarfile.open(sys.argv[1], 'a', format=tarfile.USTAR_FORMAT) as archive:
    version = tarfile.TarInfo('version')
    version.size = 5
    archive.addfile(version, io.BytesIO(b'1.2.0'))
PYTHON
zstd -qf "$W/late-version.tar" -o "$LATE" || exit 1
check "version after the manifest, peek" 0 "^result       manifest read" --file "$LATE" --peek
check "version after the manifest, full load" 0 "^result       verified and stored" \
  --file "$LATE" --accounts "$W/store" --workers 2 --replace

echo "snapshot_peek: $pass passed, $fail failed"
[ $fail -eq 0 ]
