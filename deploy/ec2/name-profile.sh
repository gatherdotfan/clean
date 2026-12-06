#!/bin/bash
# Name the top functions in saved profile data. With no arguments, read the
# step2 run under DATA. Accept a run directory or individual perf data files.
# With CALLERS="F G ..." (function names as the report prints them), also print
# who calls each of them, from the call graphs of a profile recorded with -g:
# the first two callers outside the runtime (Rt.*) and the drop routines.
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
python3 - "$tmp/map" "$tmp/leansol" "$repo/build/leansol" "$@" <<'PY'
from bisect import bisect_right
from collections import Counter
import hashlib
import os
from pathlib import Path
import re
import struct
import subprocess
import sys

map_path, rebuilt, binary = map(Path, sys.argv[1:4])
rebuilt_hash = hashlib.sha256(rebuilt.read_bytes()).hexdigest()
inputs = list(map(Path, sys.argv[4:])) or [Path(os.environ.get("DATA", "/var/lib/leansol")) / "step2"]
profiles = []
failed = False
for path in inputs:
    if path.is_dir():
        if path.name == "perf":
            files = sorted(path.glob("*.data"))
        else:
            files = sorted(path.glob("perf*.data")) + sorted((path / "perf").glob("*.data"))
        if not files:
            print(f"name-profile: no perf data in {path}", file=sys.stderr)
            failed = True
        profiles.extend(files)
    elif path.is_file():
        profiles.append(path)
    else:
        print(f"name-profile: no such file or directory: {path}", file=sys.stderr)
        failed = True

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
# Since leanc names its drop routines in the map, `(drop TYPE)`, every routine
# has a line and the last one ends at (end). A map without them is from an
# older leanc, whose unlisted drop routines follow the last named routine.
drops_named = any(name.startswith("(drop ") for _, name in entries)
callers_of = os.environ.get("CALLERS", "").split()

# perf normally displays an unresolved user symbol as a file offset. The
# static ELF has no section table, but its executable PT_LOAD maps those
# offsets to virtual addresses. Also accept already-absolute addresses.
with rebuilt.open("rb") as elf:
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


def name_of(ip):
    """The routine at `ip` (a file offset or a virtual address in leansol), or None."""
    if offset <= ip < offset + filesz:
        ip = vaddr + ip - offset
    if starts[0] <= ip < starts[-1]:
        # With an older leanc, the last named routine is followed by unlisted
        # drop routines: only its first instruction is identified by the map.
        if not drops_named and ip > starts[-2]:
            return "(unnamed)"
        return entries[bisect_right(starts, ip) - 1][1]
    return None


def function_name(symbol, dso):
    if dso == "leansol" or Path(dso) == binary:
        address = re.fullmatch(r"\[\.\]\s+(0x[0-9a-fA-F]+)", symbol)
        if address:
            name = name_of(int(address[1], 16))
            if name:
                return name
    return f"{dso}  {symbol}"


def callers(path):
    """For each function in CALLERS, its first two callers outside Rt.* and the drop routines, by share of
    the samples in it. `perf script -F ip` prints a sample's call chain one address a line, leaf first, and a
    blank line after it (without -g, one address a line and no blank lines: no callers to give)."""
    command = ["perf", "script", "-i", str(path), "-F", "ip"]
    result = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, check=True)
    text = result.stdout
    blocks = [b.split() for b in re.split(r"\n\s*\n", text) if b.strip()]
    if "\n\n" not in text.replace(" ", "").replace("\t", ""):
        blocks = [[ip] for b in blocks for ip in b]  # no call chains: each line is a sample
    in_it = Counter()
    chains = {f: Counter() for f in callers_of}

    def frame(ip):
        return name_of(int(ip, 16)) or "(elsewhere)"

    for block in blocks:
        leaf = frame(block[0])
        if leaf not in chains:
            continue
        in_it[leaf] += 1
        up = [n for n in map(frame, block[1:]) if not (n.startswith("Rt.") or n.startswith("(drop ") or n == leaf)]
        up += ["?", "?"]
        chains[leaf][f"{leaf} <- {up[0]} <- {up[1]}"] += 1
    for f in callers_of:
        print(f"callers of {f} ({in_it[f]} samples):")
        for chain, n in sorted(chains[f].items(), key=lambda row: (-row[1], row[0]))[:15]:
            print(f"{100 * n / in_it[f]:6.2f}%  {chain}")


def report(path):
    try:
        saved = Path(str(path) + ".sha256").read_text()
    except FileNotFoundError:
        raise ValueError("missing recorded binary SHA-256") from None
    if not re.fullmatch(r"[0-9a-f]{64}\n?", saved):
        raise ValueError("invalid recorded binary SHA-256")
    if saved.rstrip("\n") != rebuilt_hash:
        raise ValueError("recorded binary SHA-256 differs from the rebuilt binary")
    command = ["perf", "report", "-i", str(path), "--stdio", "--no-children", "-g", "none",
               "--sort", "sym", "--fields", "period,sym,dso", "-t", "|", "--percent-limit", "0"]
    result = subprocess.run(command, stdout=subprocess.PIPE, text=True, check=True)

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
                raise ValueError(f"unexpected perf report row: {line}")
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
        drops = sum(period for name, period in totals.items() if name.startswith("(drop "))
        if drops:
            print(f"{100 * drops / total:6.2f}%  (all drop routines)")
    if callers_of:
        callers(path)


for profile in dict.fromkeys(profiles):
    try:
        report(profile)
    except subprocess.CalledProcessError as error:
        print(f"name-profile: perf report failed for {profile} (exit {error.returncode})", file=sys.stderr)
        failed = True
    except (OSError, ValueError) as error:
        print(f"name-profile: cannot report {profile}: {error}", file=sys.stderr)
        failed = True
sys.exit(1 if failed else 0)
PY
