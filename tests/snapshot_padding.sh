#!/bin/sh
# An account file's records are aligned to 8 bytes: after an account whose data ends elsewhere come up to 7
# bytes of padding. The bytes of the archive arrive in pieces, and a piece may end inside that padding; the
# load must go on in the next piece where the padding ends, not at its first byte.
#
# The archive here is the snapshot of slot 444 unpacked and written again in Zstandard blocks stored raw:
# one frame up to the end of an account's data (where its padding starts), then a frame to be skipped, of
# 1 MiB, then a frame of the rest. A file is read 1 MiB at a time, so the first piece unpacked ends where
# the padding starts. (In a process of its own the unpacker writes each piece to a pipe; how the pipe hands
# them on is the kernel's, so --one-process is the load that is sure to be cut there.)
#
#   tests/snapshot_padding.sh      (needs build/leanc, build/leansol and python3)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
W=build/tests/padding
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
  if why != "" || !(← Sys.writeFileAtomic "build/tests/padding/444.tar" tar) then
    IO.println s!"cannot unpack: {why}"
    Sys.exit 1
EOF
if ! build/leanc -I rt -I lib -o $W/unpack $W/unpack.lean 2> $W/unpack.err; then
  echo "FAIL  the unpacker could not be made"; cat $W/unpack.err; exit 1
fi
$W/unpack || exit 1

# where the padding of an account starts (not the last of its file), and the archive cut there
python3 - $W/444.tar $W/$NAME > $W/cut.txt <<'EOF'
import sys
tar = open(sys.argv[1], "rb").read()
cut = 0
o = 0
while cut == 0 and o + 512 <= len(tar) and any(tar[o:o + 512]):
    name = tar[o:o + 100].split(b"\0")[0].decode()
    size = int(tar[o + 124:o + 136].split(b"\0")[0].strip() or b"0", 8)
    body = o + 512
    if name.startswith("accounts/"):
        r, end = body, body + size
        while r + 136 <= end:
            data_end = r + 136 + int.from_bytes(tar[r + 8:r + 16], "little")
            following = r + (136 + int.from_bytes(tar[r + 8:r + 16], "little") + 7) // 8 * 8
            if data_end > end:
                break
            if data_end % 8 != 0 and following < end:
                cut = data_end
                break
            r = following
    o = body + (size + 511) // 512 * 512
if cut == 0:
    sys.exit("no account with padding after it")

def frame(body):
    # magic, no checksum or content size, a window of 128 KiB; raw blocks (kind 0) of up to 128 KiB
    out = bytearray(b"\x28\xb5\x2f\xfd\x00\x38")
    for at in range(0, len(body), 131072):
        piece = body[at:at + 131072]
        last = at + 131072 >= len(body)
        out += ((len(piece) << 3) | last).to_bytes(3, "little") + piece
    return out

first = frame(tar[:cut])
assert len(first) < 1048576
skipped = b"\x50\x2a\x4d\x18" + (1048576).to_bytes(4, "little") + bytes(1048576)
open(sys.argv[2], "wb").write(first + skipped + frame(tar[cut:]))
print(cut, cut % 8)
EOF
[ -s $W/cut.txt ] || { echo "FAIL  the archive could not be cut"; exit 1; }

for mode in --one-process ""; do
  $B snapshot $mode --file $W/$NAME --accounts $W/store --workers 2 --replace --nodes 127.0.0.1:9 > $W/out.txt 2>&1
  code=$?
  if [ $code -eq 0 ] && grep -q "^result       verified" $W/out.txt; then
    echo "ok    cut at byte $(cut -d' ' -f1 $W/cut.txt) of the tar, in an account's padding${mode:+ ($mode)}"; pass=$((pass + 1))
  else
    echo "FAIL  cut at byte $(cut -d' ' -f1 $W/cut.txt) of the tar, in an account's padding${mode:+ ($mode)} (exit $code)"
    tail -3 $W/out.txt; fail=$((fail + 1))
  fi
done

echo "snapshot_padding: $pass passed, $fail failed"
[ $fail -eq 0 ]
