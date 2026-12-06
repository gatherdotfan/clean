#!/usr/bin/env bash
# Step 1 of the EC2 test: everything that needs no network, with the network taken away.
#
#   deploy/ec2/step1-offline.sh            # as the user who ran setup.sh; asks for sudo once
#   REPS=10 OUT=/var/lib/leansol/results/run2 deploy/ec2/step1-offline.sh
#
# It re-starts itself in a fresh network namespace that holds only the loopback interface, as the same
# user, so nothing it runs can reach anything off the machine. Inside it runs, each step recorded and
# the next one run even if it fails:
#   - the machine: processor, memory, disks, kernel, and the processor features the client detects;
#   - `make test`: every test against its expected output;
#   - `make proofs`: the theorems, checked by the official Lean toolchain, and the axioms each rests on;
#   - `make lean-gaps`: the official toolchain type-checks every Lean file the client is built from;
#   - the crypto probe (deploy/ec2/bench/crypto.lean): per-operation cost of ed25519, PoH, BLAKE3...;
#   - the snapshot-load probe (deploy/ec2/bench/snapload.lean): where the time of `leansol snapshot`'s
#     parent process goes (Zstandard, tar, routing accounts, pipes), stage by stage;
#   - the workloads in deploy/ec2/bench.py: a mainnet block, the test snapshot, account lookups, the
#     transaction and AMM examples.
# Results: $OUT/results.txt (the summary, with each step's exit code), $OUT/*.log, $OUT/bench.jsonl.
set -uo pipefail

REPO=$(cd "$(dirname "$0")/../.." && pwd)
SELF="$REPO/deploy/ec2/step1-offline.sh"
DATA=${DATA:-/var/lib/leansol}
REPS=${REPS:-5}
OUT=${OUT:-$DATA/results/step1-$(date -u +%Y%m%dT%H%M%SZ)}
# OUT is relative to the caller, including after the restart and cd below.
case "$OUT" in /*) ;; *) OUT="$PWD/$OUT" ;; esac

if [ "${INSIDE_NETNS:-}" != 1 ]; then
  [ "$(id -u)" != 0 ] || { echo "step1: run as the test user, not as root"; exit 1; }
  [ -x "$REPO/build/leansol" ] || { echo "step1: build first (sudo deploy/ec2/setup.sh, or make)"; exit 1; }
  mkdir -p "$OUT"
  echo "step1: results in $OUT"
  # unshare --net needs root; setpriv then drops back to this user inside the namespace.
  exec sudo unshare --net -- sh -c 'ip link set lo up && exec setpriv --reuid="$1" --regid="$2" --init-groups \
    env INSIDE_NETNS=1 HOME="$3" PATH="$3/.elan/bin:$PATH" DATA="$4" REPS="$5" OUT="$6" "$7"' \
    step1 "$(id -u)" "$(id -g)" "$HOME" "$DATA" "$REPS" "$OUT" "$SELF"
fi

cd "$REPO" || exit 1
R="$OUT/results.txt"
note() { printf '%s\n' "$*" | tee -a "$R"; }

# Assert the isolation before anything else runs.
links=$(ip -o link show | awk -F': ' '{print $2}' | tr '\n' ' ')
if [ "$links" != "lo " ]; then
  note "step1: refusing to run: network interfaces here are '$links', expected only 'lo'"
  exit 1
fi

failed=0
step() {  # step NAME COMMAND...: run, log to $OUT/NAME.log, record the exit code and the time taken
  local name=$1; shift
  local t0 t1 rc
  t0=$(date +%s)
  "$@" > "$OUT/$name.log" 2>&1
  rc=$?
  t1=$(date +%s)
  note "$(printf '%-14s rc=%-3s %6ss   %s' "$name" "$rc" "$((t1 - t0))" "$(tail -n 1 "$OUT/$name.log")")"
  [ "$rc" = 0 ] || failed=$((failed + 1))
  return "$rc"
}

note "lean-solana-client, step 1 (offline), $(date -u +%FT%TZ)"
note "commit $(git rev-parse HEAD 2>/dev/null || echo unknown), network interfaces: $links"
note ""
{
  echo "== lscpu"; lscpu
  echo "== nproc"; nproc
  echo "== free -g"; free -g
  echo "== uname -a"; uname -a
  echo "== df -h $DATA"; df -h "$DATA"
  echo "== lsblk"; lsblk -o NAME,MODEL,SIZE,MOUNTPOINT
  echo "== ulimit -n"; ulimit -n
} > "$OUT/system.log" 2>&1
note "machine: $(lscpu | awk -F': *' '/^Model name/ {print $2; exit}'), $(nproc) threads, $(free -g | awk '/^Mem:/ {print $2}') GiB"

# These probes include code from rt and lib and must match this checkout and compiler.
build_probe() {
  step "build-$1" build/leanc -I rt -I lib -o "build/ec2-$1" "deploy/ec2/bench/$1.lean"
}
if build_probe cpu; then
  step cpu build/ec2-cpu
  note "cpu: $(cat "$OUT/cpu.log")"
fi
note ""

step test       make test
step proofs     make proofs
step lean-gaps  make lean-gaps

crypto() {
  local _
  for _ in $(seq 1 "$REPS"); do build/ec2-crypto || return 1; done
}
if build_probe crypto; then
  step crypto crypto
  note "$(sed 's/^/  crypto: /' "$OUT/crypto.log")"
fi
if build_probe snapload; then
  step snapload build/ec2-snapload tests/snapshots/snapshot-1200-9r67SHZcBSFAZhBiAw2cgPsB5TsArx9nHqasU2regDhs.tar.zst 20
  note "$(sed 's/^/  snapload: /' "$OUT/snapload.log")"
fi

work="$DATA/bench/step1-$$"
step bench python3 deploy/ec2/bench.py "$REPS" "$OUT/bench.jsonl" "$work"
note "$(sed -n '/^median/,$p' "$OUT/bench.log")"
note ""
note "account stores of the bench are in $work: remove them when done."
note "steps failed: $failed"
[ "$failed" = 0 ]
