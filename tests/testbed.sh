#!/bin/sh
# A few short stub replays cover a fixed range with a skipped slot and a
# checkpoint older than state-final. No AWS credentials or Solana node.
set -eu
cd "$(dirname "$0")/.."
runner=deploy/ec2/testbed.sh
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
base=$tmp/run4
mkdir -p "$base/archive" "$base/state-pre/live" "$base/step2/blocks" "$base/state-final" "$tmp/bin"
printf 'pristine\n' > "$base/state-pre/state.json"
touch "$base/archive/snapshot-100-1111.tar.zst" "$base/archive/incremental-snapshot-100-101-2222.tar.zst"
touch "$base/state-pre/manifest.bin" "$base/state-pre/live/bank.bin"
printf 'later\n' > "$base/state-final/state.json"
for slot in 99 100 102 104; do echo "$slot" > "$base/step2/blocks/$slot.block"; done
cat > "$tmp/bin/leansol" <<'PY'
#!/usr/bin/env python3
from pathlib import Path
import os
import socket
import sys
import time

assert [n for _, n in socket.if_nameindex()] == ['lo']
here = Path(__file__).parent
mode = (here / 'mode').read_text().strip()
args = sys.argv[1:]
if args == ['--help']:
    print('  --identity FILE\n  --new-node-only')
    sys.exit(0)
if args[0] == 'snapshot':
    stub = (here / 'snapshot-stub').read_text().strip()
    os.execv(sys.executable, [sys.executable, stub, 'stub', *args])
assert args[0] == 'replay'
if args == ['replay', '--help']:
    print('  --state DIR\n  --blocks DIR     leansol block SLOT --save PATH\n  --count N')
    print('  --resume\n  --timing\n  --workers N\n  --future-replay N')
    if mode == 'cache':
        print('  --account-cache GB\n  --account-cache-check')
    if mode == 'lattice':
        print('  --lattice-deltas\n  --lattice-deltas-check')
    if mode == 'precompiles':
        print('  --signatures N\n  --check-precompiles')
    sys.exit(0)
assert args[:8] == ['replay', '--state', args[2], '--blocks', args[4], '--count', '2',
                '--timing']
assert args[8] == '--resume'
flags = args[9:]
state = Path(args[2])
assert (state / 'state.json').read_text() == 'pristine\n'
assert not (state / 'written').exists()
(state / 'written').touch()
(state / 'state.json').write_text('mutated')
assert sorted(p.name for p in Path(args[4]).iterdir()) == ['100.block', '102.block']
with (here / 'runs').open('a') as f:
    print(' '.join(flags) or '(default)', file=f)
for flag, failure in [
    ('--account-cache-check', 'the account cache holds key as 5 lamports, where the store has 6'),
    ('--lattice-deltas-check', "slot 100: the lattice hash added up from the workers' deltas is not the one worked out account by account"),
    ('--check-precompiles', "slot 100: the signature checkers' codes for transaction 0 differ from those worked out here"),
]:
    if flag in flags:
        print('leansol replay: ' + failure, flush=True)
        time.sleep(8)
        (here / 'continued').touch()
        sys.exit(0)
if mode == 'unknown' and args[-1] == '2':
    print('leansol replay: unknown option --workers')
    sys.exit(1)
for slot, duration in [(100, 19), (102, 41)]:
    print(f'timing: slot {slot}: new bank 1 ms, accounts read 3 ms, transactions run 5 ms, changes kept 2 ms, footer and closing 4 ms, lattice hash 6 ms')
    print(f'timing: slot {slot}: waited 7 ms for the signature checks')
    print(f'slot {slot}: 5 transactions (0 failed), 6 signatures, 31,400 compute units, 17 accounts changed (2 vote accounts by the footer), fees 0 · {duration} ms')
    print('  bank hash  abc')
    if mode == 'mismatch' and args[-1] == '2':
        print("  the block's xyz  (differs) · signatures valid", flush=True)
        time.sleep(8)
        (here / 'continued').touch()
        sys.exit(0)
    print("  the block's abc  MATCH · signatures valid")
print("phases       61 ms, 2 blocks final, 2 executed: cache 3 bank 2 save 0 (ms; 8 transactions run here, 0 on the workers, who took 0 ms); major faults 1 bank 1, the workers' 0")
PY
cat > "$tmp/bin/aws" <<'SH'
#!/bin/sh
set -eu
[ "$#" -eq 5 ] && [ "$1 $2 $3" = "s3 cp --no-progress" ] || exit 49
case "$4" in s3://lean-client-runs-950315822039/run4/*) ;; *) exit 49 ;; esac
key=${4#s3://lean-client-runs-950315822039/run4/}
printf '%s\n' "$key" >> "$STUB_S3/gets"
cp -- "$STUB_S3/$key" "$5"
SH
# Model an XFS destination that supports reflinks. Even such a destination
# cannot clone a source on another filesystem. Only clone behavior is stubbed.
cat > "$tmp/bin/stat" <<'SH'
#!/bin/sh
if [ "$1" = -f ] && [ "$2" = -c ] && [ "$3" = '%T' ]; then echo xfs; else exec /usr/bin/stat "$@"; fi
SH
cat > "$tmp/bin/xfs_info" <<'SH'
#!/bin/sh
echo 'data = bsize=4096 blocks=32, imaxpct=25'
echo '     = reflink=1'
SH
cat > "$tmp/bin/cp" <<'SH'
#!/bin/sh
set -eu
here=$(dirname "$0")
case "$1" in
    --reflink=always)
        [ "$2" = -- ] && [ -f "$3" ] && [ -d "$4" ]
        printf 'probe %s %s\n' "$3" "$(dirname "$4")" >> "$here/copies"
        if [ -f "$here/cross-device" ]; then echo 'Invalid cross-device link' >&2; exit 1; fi
        shift
        ;;
    -aL)
        printf 'state %s %s\n' "$2" "$4" >> "$here/copies"
        case "$2" in --reflink=always|--reflink=auto) ;; *) exit 1 ;; esac
        shift 2
        exec /bin/cp -aL "$@"
        ;;
esac
exec /bin/cp "$@"
SH
printf '%s/tests/testbed_snapshot.py\n' "$PWD" > "$tmp/bin/snapshot-stub"
chmod +x "$tmp/bin/aws" "$tmp/bin/leansol" "$tmp/bin/cp" "$tmp/bin/stat" "$tmp/bin/xfs_info"
export PATH="$tmp/bin:$PATH" STUB_S3="$base"
export PYTHONDONTWRITEBYTECODE=1
for key in archive/snapshot-100-1111.tar.zst archive/incremental-snapshot-100-101-2222.tar.zst state-pre/state.json state-pre/manifest.bin state-pre/live/bank.bin state-final/state.json \
    step2/blocks/99.block step2/blocks/100.block step2/blocks/102.block step2/blocks/104.block; do
    echo "upload: run/$key to s3://lean-client-runs-950315822039/run4/$key"
done > "$base/step2/upload.log"
# The default manifest comes from one exact-key cp. Only selected block keys are downloaded.
echo good > "$tmp/bin/mode"
"$runner" --allow-uncovered --binary "$tmp/bin/leansol" --first 100 --last 102 --out "$tmp/good" > "$tmp/good.out" 2> "$tmp/good.err" || {
    cat "$tmp/good.err" >&2
    exit 1
}
grep -Fx 'UNCOVERED replay --future-replay' "$tmp/good.out"
grep -Fx 'state copy: xfs reflink=1, reflink probe passed' "$tmp/good.out"
grep -Fx "probe $tmp/good/inputs/state-pre/state.json $tmp/good" "$tmp/bin/copies"
[ "$(grep -Fxc "state --reflink=always $tmp/good/inputs/state-pre" "$tmp/bin/copies")" -eq 4 ]
grep -Fx 'SKIP --save: absent from replay --help' "$tmp/good.err"
grep -Fx 'SKIP --reward-workers: absent from replay --help' "$tmp/good.err"
printf '%s\n' step2/upload.log archive/incremental-snapshot-100-101-2222.tar.zst archive/snapshot-100-1111.tar.zst state-final/state.json state-pre/live/bank.bin state-pre/manifest.bin \
    state-pre/state.json step2/blocks/100.block step2/blocks/102.block > "$tmp/wanted"
diff "$tmp/wanted" "$base/gets"
[ "$(cat "$base/state-pre/state.json")" = pristine ]
[ "$(cat "$tmp/good/inputs/state-pre/state.json")" = pristine ]
[ ! -e "$tmp/good/inputs/state-pre/written" ]
python3 - "$tmp/good/results.tsv" <<'PY'
import csv, json, sys
with open(sys.argv[1]) as f:
    rows = list(csv.DictReader(f, delimiter='\t'))
assert [r['flags'] for r in rows] == ['','--workers 0','--workers 2','--workers 7']
for r in rows:
    assert [r[k] for k in ('status','blocks','match','first_slot','last_slot','p50_ms','p90_ms','p99_ms')] == ['ok','2','2','100','102','19','41','41'], r
    assert json.loads(r['timing_ms']) == {'new bank':2,'accounts read':6,'transactions run':10,'changes kept':4,'footer and closing':8,'lattice hash':12,'signature checks':14}
    assert json.loads(r['interval_phases_ms']) == {'cache':3,'bank':2,'save':0}
    assert int(r['max_rss_kib']) > 0
    assert all(float(p['user_s']) >= 0 and float(p['sys_s']) >= 0 for p in json.loads(r['processes']))
PY
# --warm-cells: each cell named runs again warm, on a fresh copy read into the page cache first, in a row of its own.
: > "$tmp/bin/runs"
"$runner" --allow-uncovered --input "$base" --binary "$tmp/bin/leansol" --first 100 --last 102 --out "$tmp/warm" \
    --warm-cells 1,3 > "$tmp/warm.out" 2> "$tmp/warm.err" || {
    cat "$tmp/warm.err" >&2
    exit 1
}
printf '%s\n' '(default)' '(default)' '--workers 0' '--workers 2' '--workers 2' '--workers 7' > "$tmp/expected-runs"
diff "$tmp/expected-runs" "$tmp/bin/runs"
grep -Fx 'cell 3 (warm): p50/p90/p99 19/41/41 ms' "$tmp/warm.out"
grep -Ex 'cell 1: [1-9][0-9]* bytes of the state copy read into the page cache' "$tmp/warm.out"
[ -d "$tmp/warm/cell-0001-warm" ] && [ -d "$tmp/warm/cell-0003-warm" ] && [ ! -e "$tmp/warm/cell-0002-warm" ]
python3 - "$tmp/warm/results.tsv" <<'PY'
import csv, sys
with open(sys.argv[1]) as f:
    rows = list(csv.DictReader(f, delimiter='\t'))
assert [(r['cell'], r['page_cache']) for r in rows] == [('1','cold'),('1','warm'),('2','cold'),('3','cold'),('3','warm'),('4','cold')], rows
assert all(r['status'] == 'ok' and r['p99_ms'] == '41' for r in rows)
PY
if "$runner" --dry-run --binary "$tmp/bin/leansol" --warm-cells 0 2> "$tmp/warm-bad.err"; then exit 1; fi
grep -F -- "--warm-cells takes cell numbers" "$tmp/warm-bad.err"
# The filesystem advertises reflinks both times. The probe of the actual
# source/destination pair must govern the decision before the first replay.
touch "$tmp/bin/cross-device"
: > "$tmp/bin/runs"
: > "$tmp/bin/copies"
if "$runner" --allow-uncovered --input "$base" --binary "$tmp/bin/leansol" --first 100 --last 102 --out "$tmp/denied" 2> "$tmp/denied.err"; then exit 1; fi
grep -F 'reflink probe failed (xfs reflink=1): Invalid cross-device link' "$tmp/denied.err"
grep -F -- '--allow-slow-copy' "$tmp/denied.err"
[ ! -s "$tmp/bin/runs" ]
[ "$(cat "$tmp/bin/copies")" = "probe $base/state-pre/state.json $tmp/denied" ]
for mode in mismatch unknown; do
    echo "$mode" > "$tmp/bin/mode"
    : > "$tmp/bin/runs"
    if "$runner" --allow-uncovered --allow-slow-copy --input "$base" --binary "$tmp/bin/leansol" --first 100 --last 102 --out "$tmp/$mode" 2> "$tmp/$mode.err"; then exit 1; fi
    printf '%s\n' '(default)' '--workers 0' '--workers 2' > "$tmp/expected-runs"
    diff "$tmp/expected-runs" "$tmp/bin/runs"
    [ "$(wc -l < "$tmp/$mode/results.tsv")" -eq 4 ]
    [ ! -e "$tmp/bin/continued" ]
done
grep -F 'full copies permitted' "$tmp/mismatch.err"
[ "$(grep -Fxc "state --reflink=auto $base/state-pre" "$tmp/bin/copies")" -eq 6 ]
[ "$(cat "$base/state-pre/state.json")" = pristine ]
[ ! -e "$base/state-pre/written" ]
grep -F 'bank hash differs at slot 100' "$tmp/mismatch.err"
grep -F 'unknown option --workers' "$tmp/unknown.err"
python3 - "$tmp/mismatch/results.tsv" <<'PY'
import csv, json, sys
with open(sys.argv[1]) as f:
    r = list(csv.DictReader(f, delimiter='\t'))[-1]
assert r['status'] == 'MISMATCH' and r['blocks'] == '1' and r['match'] == '0'
assert len(json.loads(r['processes'])) >= 1 and int(r['max_rss_kib']) > 0
PY
# Every accuracy check runs with its feature on, preserves the first diagnostic,
# and stops the current process immediately even if the stub would keep going.
for mode in cache lattice precompiles; do
    echo "$mode" > "$tmp/bin/mode"
    if "$runner" --allow-uncovered --allow-slow-copy --input "$base" --binary "$tmp/bin/leansol" --first 100 --last 102 --out "$tmp/$mode" 2> "$tmp/$mode.err"; then exit 1; fi
    [ ! -e "$tmp/bin/continued" ]
done
grep -F 'the account cache holds key' "$tmp/cache.err"
grep -F "the lattice hash added up from the workers" "$tmp/lattice.err"
grep -F "the signature checkers' codes for transaction" "$tmp/precompiles.err"

# Check the comparisons themselves, including future builds advertising --save-slices.
python3 - <<'CHECK'
from argparse import Namespace
import sys
sys.path.insert(0, 'deploy/ec2')
from testbed_replay import matrix
args = Namespace(save_flag=None, reward_workers=2, save_every=1)
defs = dict.fromkeys(('--workers --worker-spin-us --dispatch --account-cache --program-cache '
                      '--lattice-deltas --reward-workers --warm --certs-aside --signatures --send-most '
                      '--blake3 --save-slices --account-cache-check --lattice-deltas-check --check-precompiles --check-certs --readers '
                      '--live --identity --votes --node --block-watch --fetchers --transactions --shadow').split(), '')
defs['--save-every'] = 'N how often to save'
cells = matrix(defs, args)
assert cells[0] == []
expected = [[], *[['--workers', str(i)] for i in (0, 2, 7)], ['--workers','7','--worker-spin-us','0'],
            *[['--workers','7','--dispatch',str(i)] for i in range(8)],
            ['--workers','7','--program-cache','0'], ['--workers','7','--lattice-deltas'],
            ['--workers','7','--readers','8'], ['--workers','7','--readers','32'], ['--readers','32'],
            ['--workers','7','--account-cache','1','--account-cache-check','--readers','32'],
            ['--workers','7','--lattice-deltas','--send-most','4096'],
            ['--workers','7','--lattice-deltas','--lattice-deltas-check'],
            ['--account-cache','0'], ['--account-cache','1'], ['--account-cache','1','--account-cache-check'],
            ['--signatures','1'], ['--signatures','1','--check-precompiles'],
            ['--signatures','1','--check-certs'], ['--blake3','native'],
            ['--reward-workers','2'], ['--save-every','1'], ['--save-every','1','--save-slices','1000'],
            ['--certs-aside'], ['--warm','100000']]
assert sorted(cells) == sorted(expected), cells
# "--save-slices" and an unknown new "--save-..." cannot impersonate the save trigger.
del defs['--save-every']
defs['--save-mystery'] = 'N'
assert not any(f.startswith('--save') for c in matrix(defs, args) for f in c)
CHECK
echo 'testbed sweep passed'
