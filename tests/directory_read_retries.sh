#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# Schedule the two generation observations in the real reader deterministically. Both banks
# contain ordinary completed publications. The sequence advances for 32 observations and then
# stays put, so the control finishes even in versions that have no retry budget.
python3 - "$tmp/probe.lean" <<'PY'
from pathlib import Path
import sys

source = Path("client/Directory.lean").read_text()
start = source.index("def read (base : UInt64)")
end = source.index("\n/--", start)
reader = source[start:end]
assert reader.count("Mem.load64 base") == 2, "expected the two generation observations in Directory.read"

observe = """
def observeForTest (base : UInt64) : IO UInt64 := do
  let calls ← Mem.load64 (base + 32)
  Mem.store64 (base + 32) (calls + 1)
  return 2 * min calls 32

"""
fixture = """
def main : IO Unit := do
  let dir ← Directory.create
  let key := (Fast.zeroed 32 32)
  let nodes := (Nodes.create 4).append key 0
  Directory.write dir (nodes.set 0 Nodes.fClient 17)
  Directory.write dir (nodes.set 0 Nodes.fClient 29)
  let moving ← Directory.read dir
  let calls ← Mem.load64 (dir + 32)
  IO.println s!"changing generations: rows {moving.count}, empty data {moving.keys.size == 0 && moving.info.size == 0}, bounded {calls > 0 && calls <= 8}"
  Mem.store64 (dir + 32) 32
  let stable ← Directory.read dir
  IO.println s!"stable generation: rows {stable.count}, key matches {stable.keys == key}, client {stable.field 0 Nodes.fClient}"
"""
Path(sys.argv[1]).write_text(source[:start] + observe +
    reader.replace("Mem.load64 base", "observeForTest base") + source[end:] + fixture)
PY
build/leanc -I rt -I lib -I client -o "$tmp/probe" "$tmp/probe.lean"
"$tmp/probe" >"$tmp/out"
cat >"$tmp/expected" <<'WANT'
changing generations: rows 0, empty data true, bounded true
stable generation: rows 1, key matches true, client 29
WANT
diff -u "$tmp/expected" "$tmp/out"
