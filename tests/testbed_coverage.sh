#!/bin/sh
# Exercise the public CLI with a future replay/snapshot flag and an unrelated node option.
set -eu
cd "$(dirname "$0")/.."
root=$(mktemp -d)
trap 'rm -rf "$root"' EXIT
runner=deploy/ec2/testbed.sh
cat > "$root/leansol" <<'STUB'
#!/bin/sh
set -eu
echo "$*" >> "$(dirname "$0")/calls"
case "$*" in
    --help) printf '  --identity KEY\n  --future-node\n' ;;
    'replay --help')
        printf '  --state DIR\n  --blocks DIR\n  --count N\n  --timing\n  --workers N\n  --node HOST\n'
        printf '  --future-replay N  check this flag; example: leansol block --save PATH\n  --private\n' ;;
    'snapshot --help')
        printf 'usage: leansol snapshot --file F [--future-snapshot]\n'
        printf '       leansol account ADDRESS [--data FILE]\n'
        printf '  --accounts DIR\n  --file ARCHIVE\n  --incremental-file ARCHIVE, --incremental-url URL\n' ;;
    *) exit 99 ;;
esac
STUB
chmod +x "$root/leansol"
if "$runner" --binary "$root/leansol" --dry-run > "$root/report" 2>&1; then exit 1; fi
grep -Fx 'UNCOVERED replay --future-replay' "$root/report"
grep -Fx 'UNCOVERED replay --private' "$root/report"
grep -Fx 'UNCOVERED snapshot --future-snapshot' "$root/report"
[ "$(grep -c '^UNCOVERED ' "$root/report")" = 3 ]
grep -Fx '  never: --identity' "$root/report"
grep -Fx '  unclassified: --future-node' "$root/report"
grep -Fx 'To test on the next live run' "$root/report"
grep -F -- '--node (replay)' "$root/report"
grep -F -- '--incremental-url (snapshot)' "$root/report"
grep -F -- '--workers 7' "$root/report"
"$runner" --binary "$root/leansol" --dry-run --allow-uncovered > "$root/override" 2>&1
grep -Fx 'UNCOVERED replay --future-replay' "$root/override"
# Real mode blocks before looking up an input, downloading or creating its output.
if "$runner" --binary "$root/leansol" --input "$root/missing" --first 1 --last 2 --out "$root/refused" > "$root/strict" 2>&1; then exit 1; fi
grep -F 'uncovered replay or snapshot flags' "$root/strict"
[ ! -e "$root/refused" ]
if "$runner" --binary "$root/leansol" --input "$root/missing" --first 1 --last 2 --out "$root/allowed" --allow-uncovered > "$root/allowed.log" 2>&1; then exit 1; fi
grep -F "$root/missing" "$root/allowed.log"
[ "$(wc -l < "$root/calls")" -eq 12 ]
# Incompatible explicit keys are rejected before the first large S3 read.
export PYTHONDONTWRITEBYTECODE=1
python3 - "$root" <<'PY'
from argparse import Namespace
from pathlib import Path
import sys
sys.path.insert(0, 'deploy/ec2')
from testbed import fetch_inputs
root = Path(sys.argv[1])
manifest = root / 'manifest'
manifest.write_text('state-pre/state.json\nstate-pre/manifest.bin\n')
args = Namespace(s3='s3://unused/stub', manifest=manifest, first=1, last=2,
                 full_key='archive/snapshot-520-1111.tar.zst', incremental_key='archive/incremental-snapshot-521-736-2222.tar.zst')
try:
    fetch_inputs(args, root / 'never-created')
except ValueError as err:
    assert 'incompatible snapshot archive pair' in str(err), err
else:
    raise AssertionError('download accepted an incompatible archive pair')
assert not (root / 'never-created').exists()
PY
echo 'testbed flag coverage passed'
