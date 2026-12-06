#!/bin/bash
# Name the top functions in saved profile data. With no arguments, read the
# step2 run under DATA. Accept a run directory or individual perf data files.
set -euo pipefail
repo=$(cd "$(dirname "$0")/../.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
(
  cd "$repo"
  build/leanc -v --whole --proven "" --kernel "" -I rt -I lib -I client \
    -m "$tmp/map" -o "$tmp/leansol" client/Main.lean
  if ! cmp -s "$tmp/leansol" build/leansol; then
    echo 'name-profile: the rebuilt binary differs from build/leansol; cannot use its map' >&2
    exit 1
  fi
)
export LC_ALL=C
python3 - "$tmp/map" "$repo/build/leansol" "$@" <<'PY'
from bisect import bisect_right
from collections import Counter
import os
from pathlib import Path
import re
import struct
import subprocess
import sys

map_path, binary = map(Path, sys.argv[1:3])
inputs = list(map(Path, sys.argv[3:])) or [Path(os.environ.get("DATA", "/var/lib/leansol")) / "step2"]
profiles = []
for path in inputs:
    if path.is_dir():
        if path.name == "perf":
            files = sorted(path.glob("*.data"))
        else:
            files = sorted(path.glob("perf*.data")) + sorted((path / "perf").glob("*.data"))
        if not files:
            sys.exit(f"name-profile: no perf data in {path}")
        profiles.extend(files)
    elif path.is_file():
        profiles.append(path)
    else:
        sys.exit(f"name-profile: no such file or directory: {path}")

# leanc emits hexadecimal virtual addresses, including global initializers and
# an exclusive (end) sentinel. Sort by address: inlined functions that still
# needed standalone copies can have been emitted after the initializers.
entries = []
for line in map_path.read_text().splitlines():
    address, name = line.split(maxsplit=1)
    entries.append((int(address, 16), name))
entries.sort()
if len(entries) < 2 or entries[-1][1] != "(end)":
    sys.exit("name-profile: the compiler map lacks its end address")
starts = [start for start, _ in entries]

# perf normally displays an unresolved user symbol as a file offset. The
# static ELF has no section table, but its executable PT_LOAD maps those
# offsets to virtual addresses. Also accept already-absolute addresses.
with binary.open("rb") as elf:
    header = elf.read(64)
    phoff = struct.unpack_from("<Q", header, 32)[0]
    entsize, count = struct.unpack_from("<HH", header, 54)
    for i in range(count):
        elf.seek(phoff + i * entsize)
        kind, flags, offset, vaddr, _, filesz = struct.unpack("<IIQQQQ", elf.read(40))
        if kind == 1 and flags & 1:
            break
    else:
        sys.exit("name-profile: build/leansol has no executable segment")


def function_name(symbol, dso):
    if dso == "leansol" or Path(dso) == binary:
        address = re.fullmatch(r"\[\.\]\s+(0x[0-9a-fA-F]+)", symbol)
        if address:
            ip = int(address[1], 16)
            if offset <= ip < offset + filesz:
                ip = vaddr + ip - offset
            if starts[0] <= ip < starts[-1]:
                return entries[bisect_right(starts, ip) - 1][1]
    return f"{dso}  {symbol}"


def report(path):
    command = ["perf", "report", "-i", str(path), "--stdio", "--no-children", "-g", "none",
               "--sort", "sym", "--fields", "period,sym,dso", "-t", "|", "--percent-limit", "0"]
    try:
        result = subprocess.run(command, stdout=subprocess.PIPE, text=True, check=True)
    except FileNotFoundError:
        sys.exit("name-profile: perf is not installed")
    except subprocess.CalledProcessError:
        sys.exit(f"name-profile: perf report failed for {path}")

    # Sum raw self periods before calculating shares: many individual
    # instruction addresses in the same function can each round to 0.00%.
    events = {}
    event = ""
    for line in result.stdout.splitlines():
        if line.startswith("# Samples:"):
            event = line[2:]
        elif line.strip() and not line.startswith("#"):
            fields = [field.strip() for field in line.split("|")]
            if len(fields) != 3 or not fields[0].isdigit():
                sys.exit(f"name-profile: unexpected perf report row for {path}: {line}")
            period, symbol, dso = fields
            totals = events.setdefault(event, Counter())
            totals[function_name(symbol, dso)] += int(period)

    print(path)
    if not events:
        print("  no samples")
    for event, totals in events.items():
        if event:
            print(event)
        total = sum(totals.values())
        for name, period in sorted(totals.items(), key=lambda row: (-row[1], row[0]))[:20]:
            share = 100 * period / total if total else 0
            print(f"{share:6.2f}%  {name}")


for profile in dict.fromkeys(profiles):
    report(profile)
PY
