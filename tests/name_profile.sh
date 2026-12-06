#!/bin/sh
set -eu
repo=$(cd "$(dirname "$0")/.." && pwd)
helper="$repo/deploy/ec2/name-profile.sh"
[ -x "$helper" ] || { echo 'no helper to name the self shares in the saved step2 profiles'; exit 1; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
tree="$tmp/repo with spaces"
export DATA="$tmp/data with spaces" FIXTURE="$tmp"
mkdir -p "$tree/deploy/ec2" "$tree/build" "$DATA/step2/perf" "$tmp/bin"
cp "$helper" "$tree/deploy/ec2/"
cp "$repo/build/leansol" "$tree/build/leansol"
cat > "$tmp/map" <<'MAP'
401020 Main.run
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
assert args[0] == 'report' and '--stdio' in args and '--no-children' in args
assert args[args.index('--sort') + 1] == 'sym'
assert args[args.index('--fields') + 1] == 'period,sym,dso'
assert args[args.index('-t') + 1] == '|'
f = Path(args[args.index('-i') + 1])
with open(Path(os.environ['FIXTURE']) / 'perf-calls', 'a') as log:
    print(f, file=log)
if os.environ.get('NO_PERF'):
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
"$tree/deploy/ec2/name-profile.sh" > "$tmp/report"
[ "$(wc -l < "$tmp/perf-calls")" -eq 3 ]
for value in '40.00%  Main.run' '10.00%  Main.next' '10.00%  (constant 1)' \
  '100.00%  Main.next' '100.00%  (constant 1)' '15.00%  [kernel.kallsyms]  [k] schedule' \
  '5.00%  leansol  [.] 0x0000000000001080' '10.00%  [unknown]  [.] 0x0000000000001021' \
  '10.00%  /different/build/leansol  [.] 0x0000000000001021'; do
  grep -F "$value" "$tmp/report" >/dev/null || { echo "missing from named profiles: $value"; cat "$tmp/report"; exit 1; }
done
: > "$tmp/perf-calls"
if MISMATCH=1 "$tree/deploy/ec2/name-profile.sh" > "$tmp/out" 2> "$tmp/err"; then
  echo 'reported a profile with a mismatched binary'; exit 1
fi
grep -F 'differs from build/leansol' "$tmp/err" >/dev/null
[ ! -s "$tmp/perf-calls" ] && [ ! -s "$tmp/out" ]
if NO_PERF=1 "$tree/deploy/ec2/name-profile.sh" "$DATA/step2/perf/worker-230-20261206.data" > "$tmp/out" 2> "$tmp/err"; then
  echo 'reported success when perf failed'; exit 1
fi
grep -F 'perf unavailable for this kernel' "$tmp/err" >/dev/null
echo 'shell checks passed'
