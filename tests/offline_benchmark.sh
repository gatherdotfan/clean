#!/bin/sh
# Exercise the benchmark driver with local command stand-ins.
set -eu
bench=$(cd "$(dirname "$0")/.." && pwd)/deploy/ec2/bench.py
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
mkdir -p work/acct build examples

if python3 "$bench" 1 failed.jsonl work > failed.log; then
  echo "the benchmark reported success with zero successful workloads"
  exit 1
fi
python3 - <<'PY'
import json
from pathlib import Path
runs = [json.loads(line) for line in Path('failed.jsonl').read_text().splitlines()]
assert len(runs) == 7 and all(not run['ok'] for run in runs)
PY

cat > build/leansol <<'CMD'
#!/bin/sh
case "$1" in
  block) echo '203 signatures, all valid' ;;
  snapshot) echo '= the hash the snapshot is named after' ;;
  account) echo 'lamports     1141440' ;;
  *) exit 2 ;;
esac
CMD
chmod +x build/leansol
echo "echo 'fee          5,120 lamports'" > examples/transaction.sh
echo "echo '4,690 of 200,000'" > examples/amm.sh
python3 "$bench" 1 passed.jsonl work > passed.log
python3 - <<'PY'
import json
from pathlib import Path
runs = [json.loads(line) for line in Path('passed.jsonl').read_text().splitlines()]
assert len(runs) == 7 and all(run['ok'] for run in runs)
PY
echo 'shell checks passed'
