#!/bin/sh
# Exercise the check command with a local program and stubbed RPC and registry responses.
set -eu
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/bin"
# Map the image's two absolute paths into the fixture.
sed -e "s|^ROOT=/build |ROOT=\"$work\" |" -e "s|/tmp/chain.so|$work/chain.so|g" verify/lean-verify > "$work/lean-verify"
export LEAN_VERSION=4.36.0
digest=sha256:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef
export digest
cat > "$work/bin/curl" <<'CURL'
#!/bin/sh
case "$*" in
  *"http://127.0.0.1/"*) echo '{"result":{"value":{"data":["YQ==","base64"]}}}' ;;
  *"scope=repository:midtermdev/lean-verify:pull") echo '{"token":"fixture"}' ;;
  *"/manifests/$LEAN_VERSION")
    case "$LOOKUP" in
      success) printf 'Docker-Content-Digest: %s\r\n' "$digest" ;;
      no-header) printf 'Content-Type: application/json\r\n' ;;
      failure) exit 22 ;;
    esac ;;
  *) exit 64 ;;
esac
CURL
chmod +x "$work/bin/curl"
export PATH="$work/bin:$PATH"
printf 'leanprover/lean4:v%s\n' "$LEAN_VERSION" > "$work/lean-toolchain"
sh "$work/lean-verify" init image_test 'printf a > "$OUT"' > /dev/null

image=ghcr.io/midtermdev/lean-verify
check() {
  LOOKUP=$1 sh "$work/lean-verify" check 11111111111111111111111111111111 http://127.0.0.1/ > "$work/result" 2> "$work/stderr"
  warning="warning: could not resolve the image digest; using the tag $image:$LEAN_VERSION"
  if [ "$1" = success ]; then
    if grep -Fq "$warning" "$work/stderr"; then echo 'unexpected image fallback warning'; exit 1; fi
  elif ! grep -Fxq "$warning" "$work/stderr"; then
    echo "$1: missing image fallback warning on stderr"
    exit 1
  fi
  actual=$(sed -n 's/.*--base-image \([^ ]*\) .*/\1/p' "$work/result")
  if [ "$actual" != "$2" ]; then
    echo "FAIL  $1 printed --base-image $actual (expected $2)"
    exit 1
  fi
}
check success "$image@$digest"
check failure "$image:$LEAN_VERSION"
check no-header "$image:$LEAN_VERSION"
echo 'ok    verifier commands use the image digest or the published version tag'
