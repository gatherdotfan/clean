#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# Run the same history as the native regression, counting visits at the actual
# loops. Only the fixture binary has counters. The regular client is uninstrumented.
python3 - "$tmp/probe.lean" <<'PY'
from pathlib import Path
import re
import sys

source = Path("client/RunReplay.lean").read_text()
fixture = Path("tests/recent_layers.lean").read_text()

def definition(text, name):
    start = text.index("def " + name + " (")
    return text[start:text.index("\n\n", start)]

table = definition(source, "heldAt")
table = table.replace("def heldAt (", "def countedAt (p : UInt64) (", 1)
table = table.replace(": Nat := Id.run do", ": IO Nat := do\n  bump p", 1)
needle = "  for hi : i in [0:slots.size] do"
assert table.count(needle) == 1
table = table.replace(needle, needle + "\n    bump (p + 8)")

def counted(text, name, measured):
    walk = definition(text, name).replace("def " + name + " (", "def " + measured + " (p : UInt64) (", 1)
    walk = walk.replace(": Option Sbpf.Account := Id.run do", ": IO (Option Sbpf.Account) := do", 1)
    walk, calls = re.subn(r":= ([\w.]+)\.find key", r"← countedAt p \1.slots \1.accounts key", walk)
    assert calls == 3, "expected lookups of top, below and held"
    return walk

walks = [table, counted(source, "World.recent", "countedRecent"), counted(fixture, "linearRecent", "countedLinear")]
fixture = fixture.replace("-- fixture instrumentation", "\n\n".join(walks))
# Use the actual layer construction, which also lets this comparison run on the old revision.
if "c.layers.push world.top," in source:
    fixture = fixture.replace(":= layer.seal", ":= layer")
fixture = fixture.replace("let old := linearRecent w k", "let old ← countedLinear p w k")
fixture = fixture.replace("let now := w.recent k", "let now ← countedRecent (p + 16) w k")
report = """let old ← Mem.load64 p
  let oldBuckets ← Mem.load64 (p + 8)
  let now ← Mem.load64 (p + 16)
  let buckets ← Mem.load64 (p + 24)
  let lookups ← Mem.load64 (p + 32)
  IO.println s!"Held.find calls per lookup: old {old}/{lookups}, new {now}/{lookups}"
  IO.println s!"heldAt buckets read per lookup: old {oldBuckets}/{lookups}, new {buckets}/{lookups}"
  ensure (lookups > 0 && now < old && buckets < oldBuckets) "the filtered walk did not reduce probes" """
Path(sys.argv[1]).write_text(fixture.replace("-- fixture report", report.strip()))
PY
build/leanc -I rt -I lib -I client -o "$tmp/probe" "$tmp/probe.lean"
"$tmp/probe" "$tmp"
