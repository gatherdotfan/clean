#!/bin/sh
# `leansol snapshot --decoders K` decodes the archive's Zstandard frames in K processes at once. It must
# come to what one stream comes to: the same lines printed (all but the time taken), the same exit code,
# the same store byte for byte (the accounts logs, the manifest and the status cache; each load draws a
# random seed for its index, so the index files and state.json differ, and only by that), and a verified
# result: the lattice hash and the hash the snapshot is named after.
#
# Each test snapshot is loaded as it is (one frame) and remade as Agave 4.4 and later write archives, as
# many frames (here of 64 KiB of tar each, by the zstd command, with a skippable frame at the start), each
# way:
#   one   --one-process
#   own   the unpacker in a process of its own, one stream
#   k4    --decoders 4
#   k2    --decoders 2 --frame-limit 20000 (a frame not whole after 20000 bytes is decoded as it comes)
#   k3    --decoders 3 --frame-limit 1 (every frame decoded as it comes, in the unpacker)
# and with libzstd's decoder (--zstd libzstd) in place of the one in Lean:
#   zone, zown, zk4, zk3   as one, own, k4 and k3
# An archive cut short, or with a damaged frame, must fail the same way with and without --decoders, and with
# either decoder.
#
#   tests/snapshot_frames.sh      after make (needs the zstd command)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
W=build/snapshot-frames
command -v zstd > /dev/null || { echo "FAIL  snapshot_frames needs the zstd command"; exit 1; }
rm -rf $W
mkdir -p $W/many
pass=0
fail=0

# The archive remade: a skippable frame, then the tar in frames of 64 KiB each.
remake() {
  name=$(basename "$1")
  t=$W/$name.tar
  zstd -q -d -c "$1" > $t
  mkdir -p $W/split-$name
  split -b 65536 $t $W/split-$name/part-
  printf 'P*M\030\004\000\000\000skip' > $W/many/$name
  for p in $W/split-$name/part-*; do zstd -q -c "$p" >> $W/many/$name; done
}

load() { # ARCHIVE TAG OPTIONS...
  a=$1
  d=$W/$2
  shift 2
  $B snapshot --file "$a" --accounts $d --workers 4 --replace --nodes 127.0.0.1:9 "$@" > $d.out 2>&1
  echo "exit $?" >> $d.out
  grep -v "verified and stored in" $d.out | sed -e "s|$d|STORE|g" -e 's/^disk .* free in/disk free in/' > $d.cmp
}

same() { # A B: the same lines and the same store
  why=""
  cmp -s $W/$1.cmp $W/$2.cmp || why="$why printed"
  for x in $(cd $W/$2 && ls); do
    case $x in
    index-*|state.json) ;;
    *) cmp -s $W/$1/$x $W/$2/$x || why="$why $x" ;;
    esac
  done
  [ "$(cd $W/$1 && ls | tr '\n' ' ')" = "$(cd $W/$2 && ls | tr '\n' ' ')" ] || why="$why files"
  echo "$why"
}

n=0
for f in tests/snapshots/*.tar.zst; do
  [ -f "$f" ] || continue
  n=$((n + 1))
  remake "$f"
  for kind in one many; do
    a=$f
    [ $kind = many ] && a=$W/many/$(basename "$f")
    load "$a" $n-$kind-one --one-process
    load "$a" $n-$kind-own
    load "$a" $n-$kind-k4 --decoders 4
    load "$a" $n-$kind-k2 --decoders 2 --frame-limit 20000
    load "$a" $n-$kind-k3 --decoders 3 --frame-limit 1
    load "$a" $n-$kind-zone --one-process --zstd libzstd
    load "$a" $n-$kind-zown --zstd libzstd
    load "$a" $n-$kind-zk4 --decoders 4 --zstd libzstd
    load "$a" $n-$kind-zk3 --decoders 3 --frame-limit 1 --zstd libzstd
    for tag in one own k4 k2 k3 zone zown zk4 zk3; do
      t=$n-$kind-$tag
      bad=""
      grep -q "^exit 0$" $W/$t.out || bad="$bad exit"
      grep -q "^result       verified" $W/$t.out || bad="$bad not verified"
      grep -q "^             = the manifest's, all 2048 bytes" $W/$t.out || bad="$bad lattice hash"
      grep -q "^             = the hash the snapshot is named after" $W/$t.out || bad="$bad snapshot hash"
      [ $tag = one ] || bad="$bad$(same $n-$kind-one $t)"
      if [ -z "$bad" ]; then pass=$((pass + 1))
      else echo "FAIL  $(basename "$f") ($kind frame(s)) $tag:$bad"; fail=$((fail + 1)); fi
    done
    frames=$(sed -n 's/^frames       \([0-9,]*\) .*/\1/p' $W/$n-$kind-one.out)
    if [ $kind = one ] && [ "$frames" != 1 ]; then
      echo "FAIL  $(basename "$f"): $frames frames, not one, as it is"; fail=$((fail + 1))
    elif [ $kind = many ] && [ "$frames" -lt 3 ] 2>/dev/null; then
      echo "FAIL  $(basename "$f") remade: $frames frames"; fail=$((fail + 1))
    else
      pass=$((pass + 1))
    fi
  done
done
if [ $n -eq 0 ]; then
  echo "FAIL  no snapshot in tests/snapshots to load"
  fail=$((fail + 1))
fi

# An archive cut short (in its last frame), and ones with a damaged third frame (a block header made a
# reserved block type, which a decoder process meets; and the frame's magic number spoiled, which the unpacker
# meets) fail as one stream fails: with the same reason and exit code. (What is printed before may differ:
# one stream passes on nothing of the piece of input that was not valid, the decoders the frames before.)
f=$(ls tests/snapshots/*.tar.zst | head -1)
name=$(basename "$f")
m=$W/many/$name
size=$(wc -c < $m)
head -c $((size - 50)) $m > $W/cut.tar.zst
third=$(( 12 + $(zstd -q -c $W/split-$name/part-aa | wc -c) + $(zstd -q -c $W/split-$name/part-ab | wc -c) ))
desc=$(od -An -tu1 -j $((third + 4)) -N1 $m | tr -d ' ')
single=$(( (desc >> 5) & 1 ))
case $((desc >> 6)) in 0) fcs=$single ;; 1) fcs=2 ;; 2) fcs=4 ;; *) fcs=8 ;; esac
block=$(( third + 5 + 1 - single + fcs ))
cp $m $W/block.tar.zst
printf '\377' | dd of=$W/block.tar.zst bs=1 seek=$block conv=notrunc 2> /dev/null
cp $m $W/magic.tar.zst
printf 'XXXX' | dd of=$W/magic.tar.zst bs=1 seek=$third conv=notrunc 2> /dev/null
for case in cut block magic; do
  load $W/$case.tar.zst $case-own
  for tag in k4 k2 zown zk4; do
    case $tag in
    k4) load $W/$case.tar.zst $case-$tag --decoders 4 ;;
    k2) load $W/$case.tar.zst $case-$tag --decoders 2 --frame-limit 1 ;;
    zown) load $W/$case.tar.zst $case-$tag --zstd libzstd ;;
    zk4) load $W/$case.tar.zst $case-$tag --decoders 4 --zstd libzstd ;;
    esac
    grep "^result\|^exit" $W/$case-own.cmp > $W/$case-own.end
    grep "^result\|^exit" $W/$case-$tag.cmp > $W/$case-$tag.end
    if grep -q "^exit 0$" $W/$case-own.end || ! grep -q "^result       FAILED" $W/$case-own.end; then
      echo "FAIL  $case archive: it did not fail"; cat $W/$case-own.end; fail=$((fail + 1))
    elif cmp -s $W/$case-own.end $W/$case-$tag.end; then
      pass=$((pass + 1))
    else
      echo "FAIL  $case archive, $tag: not as one stream fails"; cat $W/$case-own.end $W/$case-$tag.end
      fail=$((fail + 1))
    fi
  done
done

echo "snapshot_frames: $pass checks passed, $fail failed"
[ $fail -eq 0 ]
