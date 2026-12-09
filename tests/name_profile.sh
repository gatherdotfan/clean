#!/bin/sh
set -eu
repo=$(cd "$(dirname "$0")/.." && pwd)
helper="$repo/deploy/ec2/name-profile.sh"
[ -x "$helper" ] || { echo 'no helper to name the self shares in the saved step2 profiles'; exit 1; }
tmp=$(mktemp -d)
worker_pid=
cleanup() {
  if [ -n "$worker_pid" ]; then
    kill "$worker_pid" 2>/dev/null || :
    wait "$worker_pid" 2>/dev/null || :
  fi
  rm -rf "$tmp"
}
trap cleanup EXIT
tree="$tmp/repo with spaces"
export DATA="$tmp/data with spaces" FIXTURE="$tmp"
mkdir -p "$tree/deploy/ec2" "$tree/build" "$DATA/step2/perf" "$tmp/bin"
cp "$helper" "$tree/deploy/ec2/"
cp "$repo/build/leansol" "$tree/build/leansol"
cat > "$tmp/map" <<'MAP'
401020 Main.run
401070 Main.lateInline
401060 Main.next
401040 (constant 1)
401080 (end)
MAP
cat > "$tree/build/leanc" <<'COMPILER'
#!/usr/bin/env python3
import os, shutil, sys
from pathlib import Path
args = sys.argv[1:]
assert args[:12] == ['-v', '--whole', '--proven', '', '--kernel', '', '-I', 'rt', '-I', 'lib', '-I', 'client']
assert args[12] == '-m' and args[14] == '-o' and args[16:] == ['client/Main.lean']
assert Path(args[15]).resolve() != Path('build/leansol').resolve()
shutil.copyfile(Path(os.environ['FIXTURE']) / 'map', args[13])
shutil.copyfile('build/leansol', args[15])
if os.environ.get('MISMATCH'):
    with open(args[15], 'ab') as out:
        out.write(b'different')
COMPILER
cat > "$tmp/bin/perf" <<'PERF'
#!/usr/bin/env python3
import os, sys
from pathlib import Path
args = sys.argv[1:]
if args[0] == 'record':
    Path(args[args.index('-o') + 1]).write_text('recorded ' + args[args.index('-p') + 1])
    sys.exit(0)
if args[0] == 'script':
    assert args[args.index('-F') + 1] == 'ip'
    print(Path(args[args.index('-i') + 1] + '.stacks').read_text(), end='')
    sys.exit(0)
assert args[0] == 'report' and '--stdio' in args and '--no-children' in args
if args[args.index('--sort') + 1] in ('dso', 'dso,symbol'):
    print('100% fixture')
    sys.exit(0)
assert args[args.index('--sort') + 1] == 'sym'
assert args[args.index('--fields') + 1] == 'period,sym,dso'
assert args[args.index('-t') + 1] == '|'
f = Path(args[args.index('-i') + 1])
with open(Path(os.environ['FIXTURE']) / 'perf-calls', 'a') as log:
    print(f, file=log)
if os.environ.get('BAD_PROFILE') == f.name:
    print('perf unavailable for this kernel', file=sys.stderr)
    sys.exit(2)
print(f.read_text(), end='')
PERF
chmod +x "$tree/build/leanc" "$tmp/bin/perf"
export PATH="$tmp/bin:$PATH"
# Exact self periods for two addresses in Main.run, a second function, an
# initializer, an address at the end sentinel, and unrelated binaries.
cat > "$DATA/step2/perf/main-20261206.data" <<EOF
# Samples: 100 of event 'cycles:u'
# Period|Symbol|Shared Object
25|[.] 0x0000000000001021|leansol
15|[.] 0x000000000000103f|$tree/build/leansol
10|[.] 0x0000000000401060|leansol
10|[.] 0x0000000000001040|leansol
5|[.] 0x0000000000001080|leansol
10|[.] 0x0000000000001021|[unknown]
10|[.] 0x0000000000001021|/different/build/leansol
15|[k] schedule|[kernel.kallsyms]
EOF
printf '%s\n' '12|[.] 0x0000000000001061|leansol' > "$DATA/step2/perf/worker-230-20261206.data"
printf '%s\n' '18|[.] 0x0000000000001041|leansol' > "$DATA/step2/perf-extra.data"
for f in "$DATA"/step2/perf/*.data "$DATA"/step2/perf-extra.data; do
  sha256sum < "$tree/build/leansol" | cut -d' ' -f1 > "$f.sha256"
done
"$tree/deploy/ec2/name-profile.sh" > "$tmp/report"
[ "$(wc -l < "$tmp/perf-calls")" -eq 3 ]
for value in '40.00%  Main.run' '10.00%  Main.next' '10.00%  (constant 1)' \
  '100.00%  Main.next' '100.00%  (constant 1)' '15.00%  [kernel.kallsyms]  [k] schedule' \
  '5.00%  leansol  [.] 0x0000000000001080' '10.00%  [unknown]  [.] 0x0000000000001021' \
  '10.00%  /different/build/leansol  [.] 0x0000000000001021'; do
  grep -F "$value" "$tmp/report" >/dev/null || { echo "missing from named profiles: $value"; cat "$tmp/report"; exit 1; }
done
# The late inline copy is listed early in the map. The map gives its start,
# but not the boundary between the body and the drop routines following it.
cat > "$tmp/tail.data" <<'PERF'
1|[.] 0x40106f|leansol
1|[.] 0x401070|leansol
1|[.] 0x00001071|leansol
1|[.] 0x40107f|leansol
PERF
cp "$DATA/step2/perf-extra.data.sha256" "$tmp/tail.data.sha256"
"$tree/deploy/ec2/name-profile.sh" "$tmp/tail.data" > "$tmp/tail-report"
for value in '25.00%  Main.next' '25.00%  Main.lateInline' '50.00%  (unnamed)'; do
  grep -F "$value" "$tmp/tail-report" >/dev/null || { cat "$tmp/tail-report"; exit 1; }
done
# A map from a leanc that names its drop routines has a line for every routine,
# the last one ending at (end): nothing is unnamed. With CALLERS, the callers
# of a function come from the call chains, past the runtime and the drops.
cp "$tmp/map" "$tmp/map-old"
cat > "$tmp/map" <<'MAP'
401020 Main.run
401078 (drop Main.State)
401070 Main.lateInline
401060 Main.next
401040 (constant 1)
401080 (end)
MAP
cat > "$tmp/tail.data.stacks" <<'STACKS'
          401061
          401078
          401021

          401062
          401010
          401025
          401045

          401021

STACKS
CALLERS='Main.next Main.lateInline' "$tree/deploy/ec2/name-profile.sh" "$tmp/tail.data" > "$tmp/tail-report"
for value in '25.00%  Main.next' '50.00%  Main.lateInline' '25.00%  (drop Main.State)' \
  '25.00%  (all drop routines)' 'callers of Main.next (2 samples):' \
  '50.00%  Main.next <- Main.run <- ?' '50.00%  Main.next <- (elsewhere) <- Main.run' \
  'callers of Main.lateInline (0 samples):'; do
  grep -F "$value" "$tmp/tail-report" >/dev/null || { echo "missing: $value"; cat "$tmp/tail-report"; exit 1; }
done
if grep -F '(unnamed)' "$tmp/tail-report" >/dev/null; then cat "$tmp/tail-report"; exit 1; fi
cp "$tmp/map-old" "$tmp/map"
: > "$tmp/perf-calls"
if MISMATCH=1 "$tree/deploy/ec2/name-profile.sh" > "$tmp/out" 2> "$tmp/err"; then
  echo 'reported a profile with a mismatched binary'; exit 1
fi
grep -F 'differs from build/leansol' "$tmp/err" >/dev/null
[ ! -s "$tmp/perf-calls" ] && [ ! -s "$tmp/out" ]
# Emulate a file still being written. The valid profile that follows must be named.
if BAD_PROFILE=main-20261206.data "$tree/deploy/ec2/name-profile.sh" \
  "$DATA/step2/perf/main-20261206.data" "$DATA/step2/perf/worker-230-20261206.data" > "$tmp/out" 2> "$tmp/err"; then
  echo 'reported success when perf failed'; exit 1
fi
grep -F 'perf unavailable for this kernel' "$tmp/err" >/dev/null
grep -F "perf report failed for $DATA/step2/perf/main-20261206.data" "$tmp/err" >/dev/null
grep -Fx "$DATA/step2/perf/worker-230-20261206.data" "$tmp/out" >/dev/null
grep -F '100.00%  Main.next' "$tmp/out" >/dev/null
[ "$(wc -l < "$tmp/perf-calls")" -eq 2 ]

# A copied profile directory can contain data from several builds, or older
# data without its hash. Never invoke perf with the wrong map for either.
mkdir "$tmp/copied"
for kind in stale missing corrupt good; do
  cp "$DATA/step2/perf/worker-230-20261206.data" "$tmp/copied/$kind.data"
done
sha256sum < "$tmp/map" | cut -d' ' -f1 > "$tmp/copied/stale.data.sha256"
echo invalid > "$tmp/copied/corrupt.data.sha256"
cp "$DATA/step2/perf-extra.data.sha256" "$tmp/copied/good.data.sha256"
: > "$tmp/perf-calls"
if "$tree/deploy/ec2/name-profile.sh" "$tmp/copied/"*.data > "$tmp/out" 2> "$tmp/err"; then
  echo 'named a profile whose binary hash was missing, invalid or from another build'; exit 1
fi
grep -F 'stale.data: recorded binary SHA-256 differs' "$tmp/err" >/dev/null
grep -F 'missing.data: missing recorded binary SHA-256' "$tmp/err" >/dev/null
grep -F 'corrupt.data: invalid recorded binary SHA-256' "$tmp/err" >/dev/null
[ "$(cat "$tmp/perf-calls")" = "$tmp/copied/good.data" ]
grep -F '100.00%  Main.next' "$tmp/out" >/dev/null

# Test both capture commands with a local shell and sleep as the sampled
# processes. The on-disk fixture client deliberately has a different hash.
cp "$repo/deploy/ec2/step2-follow.sh" "$tree/deploy/ec2/"
cat > "$tree/deploy/ec2/name-profile.sh" <<'STUB'
#!/bin/sh
set -eu
[ "$#" = "${WANT_FILES:-2}" ]
for data do
  [ -s "$data.sha256" ] || exit 1
  echo "named $(basename "$data")"
done
if [ "${FAIL_NAMER:-}" = yes ]; then echo "profile hash mismatch" >&2; exit 1; fi
STUB
cat > "$tmp/bin/id" <<'STUB'
#!/bin/sh
[ "$1" = -u ] && echo 1000
STUB
cat > "$tmp/bin/pgrep" <<'STUB'
#!/bin/sh
[ "$1" = -P ] && [ "$2" = "$MAIN_PID" ] && echo "$WORKER_PID"
STUB
chmod +x "$tmp/bin/id" "$tmp/bin/pgrep"
/bin/sleep 120 &
worker_pid=$!
export MAIN_PID=$$ WORKER_PID=$worker_pid
export LIVE_OK=the-user-lifted-the-no-live-network-rule
for command in profile profile-at; do
  export DATA="$tmp/$command"
  mkdir -p "$DATA/step2"
  echo "$MAIN_PID" > "$DATA/step2/replay.pid"
  echo 'slot 25: 1 blocks executed' > "$DATA/step2/replay.log"
  mkdir -p "$DATA/step2/perf" "$DATA/state/replay"
  touch "$DATA/step2/perf/stale.data"
  # (the roles replay writes down as it forks: the worker is profiled as one)
  printf '%s\n' "main $MAIN_PID" "$WORKER_PID w0" > "$DATA/state/replay/children"
  set -- "$command" 1
  if [ "$command" = profile-at ]; then set -- "$command" 25 1; fi
  "$tree/deploy/ec2/step2-follow.sh" "$@" > "$tmp/out"
  for p in "$MAIN_PID" "$WORKER_PID"; do
    name=worker-$p
    if [ "$p" = "$MAIN_PID" ]; then name=main; fi
    set -- "$DATA/step2/perf/$name-"*.data
    [ "$#" -eq 1 ]
    [ "$(cat "$1")" = "recorded $p" ]
    sha256sum < "/proc/$p/exe" | cut -d' ' -f1 > "$tmp/expected-hash"
    cmp "$1.sha256" "$tmp/expected-hash"
    grep -Fx "named $(basename "$1")" "$tmp/out" >/dev/null ||
      { echo "$command did not name the new $name profile"; exit 1; }
    grep -Fx "named $(basename "$1")" "$DATA/step2"/profile-*.txt >/dev/null
  done
  rm -f "$DATA/step2/perf/"*.data "$DATA/step2/perf/"*.sha256
  set -- "$command" 1
  if [ "$command" = profile-at ]; then set -- "$command" 25 1; fi
  if FAIL_NAMER=yes "$tree/deploy/ec2/step2-follow.sh" "$@" > "$tmp/out" 2> "$tmp/err"; then
    echo "$command reported success after naming failed"; exit 1
  fi
  grep -F 'profile hash mismatch' "$tmp/err" >/dev/null
done
# Without the executor's list of its processes by role (or with another executor's), no child is taken for a
# worker: the main process alone is profiled.
export DATA="$tmp/no-list"
mkdir -p "$DATA/step2/perf" "$DATA/state/replay"
echo "$MAIN_PID" > "$DATA/step2/replay.pid"
echo 'slot 25: 1 blocks executed' > "$DATA/step2/replay.log"
for list in none other; do
  rm -f "$DATA/step2/perf/"* "$DATA/state/replay/children"
  if [ "$list" = other ]; then printf '%s\n' "main 1" "$WORKER_PID w0" > "$DATA/state/replay/children"; fi
  WANT_FILES=1 "$tree/deploy/ec2/step2-follow.sh" profile 1 > "$tmp/out"
  set -- "$DATA/step2/perf/"*.data
  [ "$#" -eq 1 ] && [ "$(cat "$1")" = "recorded $MAIN_PID" ] || { echo "no list ($list): profiled $*"; exit 1; }
  sha256sum < "/proc/$MAIN_PID/exe" | cut -d' ' -f1 > "$tmp/expected-hash"
  cmp "$1.sha256" "$tmp/expected-hash"
  grep -F 'its main process only' "$tmp/out" >/dev/null || { cat "$tmp/out"; exit 1; }
done
echo 'shell checks passed'
