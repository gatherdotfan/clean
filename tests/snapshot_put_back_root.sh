#!/bin/sh
# Exercise the read-only test's root branch even on unprivileged CI runners.
set -eu
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
printf '#!/bin/sh\n[ "$1" = -u ] && echo 0\n' > "$tmp/id"
chmod +x "$tmp/id"
PATH="$tmp:$PATH" tests/snapshot_put_back.sh > "$tmp/out" || { cat "$tmp/out"; exit 1; }
for suffix in '' ' (--one-process)'; do
  grep -Fx "skip  root can write the read-only log$suffix" "$tmp/out" || {
    echo "FAIL  the read-only log skip was silent$suffix"; exit 1;
  }
done
