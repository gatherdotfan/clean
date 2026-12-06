#!/bin/sh
# A few short stub replays cover a fixed range with a skipped slot and a
# checkpoint older than state-final. No AWS credentials or Solana node.
set -eu
cd "$(dirname "$0")/.."
runner=deploy/ec2/testbed.sh
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
base=$tmp/run4
mkdir -p "$base/state-pre/live" "$base/step2/blocks" "$base/state-final" "$tmp/bin"
printf 'pristine\n' > "$base/state-pre/state.json"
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
assert args[0] == 'replay'
if args == ['replay', '--help']:
    print('  --state DIR\n  --blocks DIR     leansol block SLOT --save PATH\n  --count N')
    print('  --resume\n  --timing\n  --workers N')
    sys.exit(0)
assert args == ['replay', '--state', args[2], '--blocks', args[4], '--count', '2',
                '--timing', '--resume', '--workers', args[-1]]
state = Path(args[2])
assert (state / 'state.json').read_text() == 'pristine\n'
assert not (state / 'written').exists()
(state / 'written').touch()
(state / 'state.json').write_text('mutated')
assert sorted(p.name for p in Path(args[4]).iterdir()) == ['100.block', '102.block']
with (here / 'runs').open('a') as f:
    print(args[-1], file=f)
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
chmod +x "$tmp/bin/aws" "$tmp/bin/leansol"
export PATH="$tmp/bin:$PATH" STUB_S3="$base"
export PYTHONDONTWRITEBYTECODE=1
for key in state-pre/state.json state-pre/manifest.bin state-pre/live/bank.bin state-final/state.json \
    step2/blocks/99.block step2/blocks/100.block step2/blocks/102.block step2/blocks/104.block; do
    echo "upload: run/$key to s3://lean-client-runs-950315822039/run4/$key"
done > "$base/step2/upload.log"
# The default manifest comes from one exact-key cp. Only selected block keys are downloaded.
echo good > "$tmp/bin/mode"
"$runner" --binary "$tmp/bin/leansol" --first 100 --last 102 --out "$tmp/good" 2> "$tmp/good.err"
grep -Fx 'SKIP --save: absent from replay --help' "$tmp/good.err"
grep -Fx 'SKIP --reward-workers: absent from replay --help' "$tmp/good.err"
printf '%s\n' step2/upload.log state-final/state.json state-pre/live/bank.bin state-pre/manifest.bin \
    state-pre/state.json step2/blocks/100.block step2/blocks/102.block > "$tmp/wanted"
diff "$tmp/wanted" "$base/gets"
[ "$(cat "$base/state-pre/state.json")" = pristine ]
[ "$(cat "$tmp/good/inputs/state-pre/state.json")" = pristine ]
[ ! -e "$tmp/good/inputs/state-pre/written" ]
python3 - "$tmp/good/results.tsv" <<'PY'
import csv, json, sys
with open(sys.argv[1]) as f:
    rows = list(csv.DictReader(f, delimiter='\t'))
assert [r['flags'] for r in rows] == ['--workers 0','--workers 2','--workers 7']
for r in rows:
    assert [r[k] for k in ('status','blocks','match','first_slot','last_slot','p50_ms','p90_ms','p99_ms')] == ['ok','2','2','100','102','19','41','41'], r
    assert json.loads(r['timing_ms']) == {'new bank':2,'accounts read':6,'transactions run':10,'changes kept':4,'footer and closing':8,'lattice hash':12,'signature checks':14}
    assert json.loads(r['interval_phases_ms']) == {'cache':3,'bank':2,'save':0}
    assert int(r['max_rss_kib']) > 0
    assert all(float(p['user_s']) >= 0 and float(p['sys_s']) >= 0 for p in json.loads(r['processes']))
PY
for mode in mismatch unknown; do
    echo "$mode" > "$tmp/bin/mode"
    : > "$tmp/bin/runs"
    if "$runner" --input "$base" --binary "$tmp/bin/leansol" --first 100 --last 102 --out "$tmp/$mode" 2> "$tmp/$mode.err"; then exit 1; fi
    printf '0\n2\n' > "$tmp/expected-runs"
    diff "$tmp/expected-runs" "$tmp/bin/runs"
    [ "$(wc -l < "$tmp/$mode/results.tsv")" -eq 3 ]
    [ ! -e "$tmp/bin/continued" ]
done
grep -F 'bank hash differs at slot 100' "$tmp/mismatch.err"
grep -F 'unknown option --workers' "$tmp/unknown.err"
python3 - "$tmp/mismatch/results.tsv" <<'PY'
import csv, json, sys
with open(sys.argv[1]) as f:
    r = list(csv.DictReader(f, delimiter='\t'))[-1]
assert r['status'] == 'MISMATCH' and r['blocks'] == '1' and r['match'] == '0'
assert len(json.loads(r['processes'])) >= 1 and int(r['max_rss_kib']) > 0
PY
# Construct every combination without starting a thousand fake workers.
python3 - <<'PY'
import argparse, importlib.util
spec = importlib.util.spec_from_file_location('testbed', 'deploy/ec2/testbed.py')
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
options = ['--state DIR','--blocks DIR','--count N','--timing','--workers N','--worker-spin-us N','--dispatch N',
           '--account-cache GB','--program-cache MB','--lattice-deltas','--reward-workers N','--save']
cells = list(m.matrix('\n'.join('  '+x for x in options), argparse.Namespace(save_flag=None,reward_workers=2,save_every=1), False))
assert len(cells) == len(set(tuple(c) for c in cells)) == 1536
assert all('--live' not in c and '--identity' not in c and '--votes' not in c for c in cells)
assert set(c[c.index('--dispatch')+1] for c in cells) == set(map(str,range(8)))
PY
echo 'testbed sweep passed'
