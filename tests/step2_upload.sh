#!/bin/sh
set -eu
. "$(dirname "$0")/step2_fixture.sh"
export STUB_LOG="$tmp/writes" S3_LOG="$tmp/s3-upload.log" DEST='s3://fixture/run'
mkdir -p "$DATA/state-pre" "$DATA/state-partial.part" "$DATA/state/live" "$DATA/state/replay/programs" "$DATA/step2/blocks"
printf aaa > "$DATA/state-pre/ok"
printf bbbbb > "$DATA/state-pre/failed"
printf ccccccc > "$DATA/step2/blocks/a block"
printf ddddddddddd > "$DATA/state/state.json"
printf rewards > "$DATA/state/live/rewards.bin"
printf stakes > "$DATA/state/live/stakes-1100.bin"
printf bank > "$DATA/state/live/bank.bin"
printf cache > "$DATA/state/replay/programs/a program"
printf stale > "$DATA/state/bank.bin"
printf x > "$DATA/state/private"
printf y > "$DATA/state-partial.part/unfinished"
cat > "$tmp/bin/aws" <<'STUB'
#!/usr/bin/env python3
from pathlib import Path
import os, sys
args = sys.argv[1:]
if args[:2] != ['s3', 'cp']:
    sys.exit('AccessDenied: only PutObject is granted')
excluded = None
if '--exclude' in args:
    index = args.index('--exclude')
    excluded = args[index + 1]
    del args[index:index + 2]
paths = [a for a in args[2:] if not a.startswith('--')]
source, target = Path(paths[0]), paths[1]
assert target.startswith(os.environ['DEST'] + '/')
assert ('--recursive' in args) == source.is_dir()
files = sorted(p for p in source.rglob('*') if p.is_file()) if source.is_dir() else [source]
failed = False
with open(os.environ['STUB_LOG'], 'a') as log:
    for f in files:
        if source.is_dir() and str(f.relative_to(source)) == excluded:
            continue
        dest = target.rstrip('/') + '/' + str(f.relative_to(source)) if source.is_dir() else target
        if f.name == os.environ.get('FAIL_ONE'):
            print('upload failed: ' + str(f) + ' to ' + dest, file=sys.stderr)
            failed = True
        else:
            if dest == os.environ['DEST'] + '/step2/upload.log':
                Path(os.environ['S3_LOG']).write_bytes(f.read_bytes())
            print(f'{f.stat().st_size} {dest}', file=log)
            if '--only-show-errors' not in args:
                print(f'upload: {os.path.relpath(f)} to {dest}')
sys.exit(int(failed))
STUB
(cd "$DATA" && find state state-pre state-partial.part 'step2/blocks' -type f -exec sha256sum {} +) > "$tmp/before"
for FAIL_ONE in failed '' bank.bin upload.log; do
  export FAIL_ONE
  : > "$STUB_LOG"
  rm -f "$S3_LOG"
  if [ -z "$FAIL_ONE" ]; then
    rm -f "$DATA/step2/upload.log"
  else
    printf 'earlier run\n' > "$DATA/step2/upload.log"
  fi
  rc=0; "$step2" upload "$DEST" > "$tmp/out" 2>&1 || rc=$?
  if [ -n "$FAIL_ONE" ]; then
    [ "$rc" = 1 ] || { cat "$tmp/out"; exit 1; }
    grep -F 'FAILED in part' "$tmp/out" >/dev/null
    grep -F 'upload failed:' "$DATA/step2/upload.log" >/dev/null ||
      { echo 'the failed object was not reported'; cat "$DATA/step2/upload.log"; exit 1; }
  else
    [ "$rc" = 0 ] || { cat "$tmp/out"; exit 1; }
    grep -F '5 s3://fixture/run/state-pre/failed' "$STUB_LOG" >/dev/null
  fi
  if [ "$FAIL_ONE" = upload.log ]; then
    [ ! -e "$S3_LOG" ] || { echo 'unexpected earlier upload of upload.log'; exit 1; }
  else
    [ "$(tail -1 "$STUB_LOG" | cut -d' ' -f2-)" = "$DEST/step2/upload.log" ] ||
      { echo 'upload.log was not uploaded last'; exit 1; }
    [ "$(grep -Fc " $DEST/step2/upload.log" "$STUB_LOG")" = 1 ]
    grep -F " to $DEST/state-final/state.json" "$S3_LOG" >/dev/null
    if [ "$FAIL_ONE" = failed ]; then
      grep -Fx 'earlier run' "$S3_LOG" >/dev/null
      grep -F 'upload failed:' "$S3_LOG" >/dev/null
    fi
  fi
  grep -F '7 s3://fixture/run/step2/blocks/a block' "$STUB_LOG" >/dev/null
  grep -F '3 s3://fixture/run/state-pre/ok' "$STUB_LOG" >/dev/null
  grep -F '11 s3://fixture/run/state-final/state.json' "$STUB_LOG" >/dev/null
  # Include nested paths, and keep both the snapshot root and stale flat sidecars out.
  {
    if [ "$FAIL_ONE" != bank.bin ]; then echo "$DEST/state-final/live/bank.bin"; fi
    echo "$DEST/state-final/live/rewards.bin"
    echo "$DEST/state-final/live/stakes-1100.bin"
    echo "$DEST/state-final/replay/programs/a program"
    echo "$DEST/state-final/state.json"
  } > "$tmp/expected"
  cut -d' ' -f2- "$STUB_LOG" | grep -F "$DEST/state-final/" | LC_ALL=C sort > "$tmp/actual"
  diff -u "$tmp/expected" "$tmp/actual"
  if grep -Eq 'unfinished|private' "$STUB_LOG"; then echo 'uploaded an excluded file'; exit 1; fi
  bytes=$(awk '{sum += $1} END {print sum + 0}' "$STUB_LOG")
  grep -F "$bytes bytes sent" "$tmp/out" >/dev/null || { cat "$tmp/out"; exit 1; }
done
(cd "$DATA" && sha256sum -c "$tmp/before" > /dev/null)

# A run's replay.log: the upload checks that every block it executed is kept (deploy/ec2/blocks-check.py),
# uploads either way, and fails at the end if one is missing
export FAIL_ONE=''
printf '%s\n' 'state        slot 100, bank hash 1' 'slot 103: 3 blocks executed, every bank hash matching' \
  'state        saved at slot 103, bank hash 2' > "$DATA/step2/replay.log"
for s in 101 102 103; do printf b > "$DATA/step2/blocks/$s.block"; done
: > "$STUB_LOG"; rm -f "$DATA/step2/upload.log"
rc=0; "$step2" upload "$DEST" > "$tmp/out" 2>&1 || rc=$?
[ "$rc" = 0 ] && grep -F 'upload: blocks-check: every one of the 3 blocks executed in slots 101-103 is kept' "$tmp/out" >/dev/null &&
  grep -F "$DEST/step2/blocks-check.txt" "$STUB_LOG" >/dev/null || { echo 'every block kept: the upload did not pass'; cat "$tmp/out"; exit 1; }
rm "$DATA/step2/blocks/102.block"
: > "$STUB_LOG"; rm -f "$DATA/step2/upload.log"
rc=0; "$step2" upload "$DEST" > "$tmp/out" 2>&1 || rc=$?
[ "$rc" = 1 ] && grep -F 'upload: blocks-check: MISSING 1 of the 3 blocks' "$tmp/out" >/dev/null &&
  grep -F 'blocks executed are MISSING' "$tmp/out" >/dev/null && grep -F "$DEST/step2/upload.log" "$STUB_LOG" >/dev/null ||
  { echo 'a block missing: the upload did not fail after uploading'; cat "$tmp/out"; exit 1; }
echo 'shell checks passed'
