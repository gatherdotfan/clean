#!/bin/sh
set -eu
bench=$(cd "$(dirname "$0")/.." && pwd)/deploy/ec2/bench.py
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
mkdir -p work/acct build
cat > build/leansol <<'CMD'
#!/bin/sh
[ "$1" = account ] || exit 1
if [ ! -e first ]; then
  touch first
  case "$LOOKUP" in
    error) exit 3 ;;
    wrong) echo 'lamports     7'; exit 0 ;;
  esac
fi
echo 'lamports     1141440'
CMD
chmod +x build/leansol
for mode in error wrong valid; do
  rm -f first
  # The other workloads have no fixtures. Inspect just the ten-lookup result.
  LOOKUP="$mode" python3 "$bench" 1 "$mode.jsonl" work > "$mode.log" || :
done
python3 - <<'PY'
import json
from pathlib import Path
for mode in ('error', 'wrong', 'valid'):
    rows = (json.loads(line) for line in Path(mode + '.jsonl').read_text().splitlines())
    lookup = next(row for row in rows if row['name'] == 'account_lookup_x10')
    if lookup['ok'] != (mode == 'valid'):
        raise SystemExit(f"{mode}: ten-lookup result was ok={lookup['ok']}")
PY
echo 'shell checks passed'
