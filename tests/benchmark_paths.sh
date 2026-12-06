#!/bin/sh
set -eu
bench=$(cd "$(dirname "$0")/.." && pwd)/deploy/ec2/bench.py
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
mkdir -p build examples
cat > build/leansol <<'CMD'
#!/usr/bin/env python3
import sys
if '--accounts' in sys.argv:
    with open('stores', 'a') as f:
        print(sys.argv[sys.argv.index('--accounts') + 1], file=f)
print({'snapshot': '= the hash the snapshot is named after',
       'account': 'lamports     1141440',
       'block': '203 signatures, all valid'}[sys.argv[1]])
CMD
chmod +x build/leansol
echo "echo 'fee          5,120 lamports'" > examples/transaction.sh
echo "echo '4,690 of 200,000'" > examples/amm.sh
python3 "$bench" 1 results.jsonl 'work dir' > benchmark.log
python3 - <<'PY'
from collections import Counter
from pathlib import Path
actual = Counter(Path('stores').read_text().splitlines())
expected = Counter({'work dir/acct': 11, 'work dir/snap-0-w4': 1,
                    'work dir/snap-0-w16': 1, 'work dir/snap-0-w1': 1})
if actual != expected:
    raise SystemExit(f'account-store arguments received: {dict(actual)}')
PY
echo 'shell checks passed'
