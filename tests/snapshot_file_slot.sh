#!/bin/sh
# An account file in a snapshot is named after the slot its accounts were last written in
# (accounts/<slot>.<id>), and the store keeps that slot with each account: it decides which of two versions
# is the newer, in the load and in every update after it. The lattice hash covers no slot, so an archive
# whose newest account file is renamed to a slot after the bank's still hashes right; it must be refused.
#
# The archive here is the snapshot of slot 444 unpacked, its newest account file renamed to slot 99999,
# and written again in Zstandard blocks stored raw.
#
#   tests/snapshot_file_slot.sh      (needs build/leanc, build/leansol and python3)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
W=build/tests/file-slot
NAME=snapshot-444-CFJEVKJdfZAFvBh57ZeCE3KD8LvuWbL753ScyFwGvvio.tar.zst
mkdir -p $W
pass=0
fail=0

# the archive unpacked, by the client's own Zstandard decoder
cat > $W/unpack.lean <<'EOF'
import Sys
import Encoding.Zstd

def main : IO Unit := do
  let archive ← IO.FS.readBinFile "tests/snapshots/snapshot-444-CFJEVKJdfZAFvBh57ZeCE3KD8LvuWbL753ScyFwGvvio.tar.zst"
  let (tar, why) := Zstd.decompress archive
  if why != "" || !(← Sys.writeFileAtomic "build/tests/file-slot/444.tar" tar) then
    IO.println s!"cannot unpack: {why}"
    Sys.exit 1
EOF
if ! build/leanc -I rt -I lib -o $W/unpack $W/unpack.lean 2> $W/unpack.err; then
  echo "FAIL  the unpacker could not be made"; cat $W/unpack.err; exit 1
fi
$W/unpack || exit 1

python3 - $W/444.tar $W/$NAME > $W/renamed.txt <<'EOF'
import sys
tar = bytearray(open(sys.argv[1], "rb").read())
newest, at = -1, 0
o = 0
while o + 512 <= len(tar) and any(tar[o:o + 512]):
    name = tar[o:o + 100].split(b"\0")[0].decode()
    size = int(tar[o + 124:o + 136].split(b"\0")[0].strip() or b"0", 8)
    if name.startswith("accounts/") and int(name[9:].split(".")[0]) > newest:
        newest, at = int(name[9:].split(".")[0]), o
    o += 512 + (size + 511) // 512 * 512
old = tar[at:at + 100].split(b"\0")[0]
new = b"accounts/99999." + old.split(b".")[1]
tar[at:at + 100] = new + bytes(100 - len(new))
# the header's checksum: the sum of its bytes, the checksum's own 8 read as spaces
tar[at + 148:at + 156] = b" " * 8
tar[at + 148:at + 156] = b"%06o\0 " % sum(tar[at:at + 512])
out = bytearray(b"\x28\xb5\x2f\xfd\x00\x38")
for o in range(0, len(tar), 131072):
    piece = tar[o:o + 131072]
    out += ((len(piece) << 3) | (o + 131072 >= len(tar))).to_bytes(3, "little") + piece
open(sys.argv[2], "wb").write(out)
print(old.decode(), "->", new.decode())
EOF
[ -s $W/renamed.txt ] || { echo "FAIL  the archive could not be made"; exit 1; }

for mode in "" --one-process; do
  $B snapshot $mode --file $W/$NAME --accounts $W/store --workers 2 --replace --nodes 127.0.0.1:9 > $W/out.txt 2>&1
  code=$?
  if [ $code -ne 0 ] && grep -q "an account file is of slot 99999, after the snapshot's slot 444" $W/out.txt; then
    echo "ok    $(cat $W/renamed.txt): refused${mode:+ ($mode)}"; pass=$((pass + 1))
  else
    echo "FAIL  $(cat $W/renamed.txt): not refused${mode:+ ($mode)} (exit $code)"; tail -3 $W/out.txt; fail=$((fail + 1))
  fi
done

echo "snapshot_file_slot: $pass passed, $fail failed"
[ $fail -eq 0 ]
