#!/bin/sh
# Make each missing-version run print a premature manifest while retaining its normal error.
set -eu
cd "$(dirname "$0")/.."
real=$PWD/build/leansol
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/tests" "$tmp/build"
cp tests/snapshot_peek.sh "$tmp/tests/"
ln -s "$PWD/tests/snapshots" "$tmp/tests/snapshots"
cat > "$tmp/build/leansol" <<'CLIENT'
#!/bin/sh
for arg do
  case $arg in */no-version/*) echo 'slot 444 · block height 444'; break;; esac
done
exec "$REAL_CLIENT" "$@"
CLIENT
chmod +x "$tmp/build/leansol"
if REAL_CLIENT=$real "$tmp/tests/snapshot_peek.sh" > "$tmp/out"; then
  echo 'FAIL  snapshot_peek accepted a premature manifest'; exit 1
fi
for command in peek load; do
  for unpack in default --one-process; do
    grep -Fx "FAIL  $command ($unpack) reported a manifest before its version was known" "$tmp/out" || {
      echo "FAIL  the premature $command ($unpack) output went unchecked"; exit 1;
    }
  done
done
