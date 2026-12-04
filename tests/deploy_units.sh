#!/bin/sh
# The three systemd units in deploy/ are meant to be installed together: the node (leansol.service), the
# executor (leansol-replay.service) and the vote service (leansol-vote.service). Each one's comments say what it
# needs of the others; the command lines must give it:
#
#   - the node runs with --state and --spool (the executor's comments), and --vote-port the vote service's
#     --port (8004 by default; the vote service's comments);
#   - the executor tells the vote service of blocks on the port it hears the executor on (--events, 8005 by
#     default): it runs with --votes that port, and so writes each epoch's validators where the vote service
#     reads them (STATE/replay/signers-EPOCH.bin).
#
# The last is also checked by running: the executor's command line from its unit, on a store loaded from
# tests/snapshots/snapshot-444 in place of /var/lib/leansol/state, for 8 s, with a listener on the vote
# service's events port.
#
#   tests/deploy_units.sh        after make
set -u
cd "$(dirname "$0")/.."
B=build/leansol
mkdir -p build
W=$(mktemp -d build/deploy-units.XXXXXX)
pass=0
fail=0
check() {  # check WHAT CONDITION-EXIT-CODE
  if [ "$2" -eq 0 ]; then echo "ok    $1"; pass=$((pass + 1)); else echo "FAIL  $1"; fail=$((fail + 1)); fi
}
exec_of() { sed -n 's/^ExecStart=//p' deploy/$1.service; }
value_of() {  # value_of COMMAND-LINE OPTION DEFAULT
  v=$(echo " $1 " | sed -n "s/.* $2 \([^ ]*\) .*/\1/p")
  echo "${v:-$3}"
}
node=$(exec_of leansol)
replay=$(exec_of leansol-replay)
vote=$(exec_of leansol-vote)
votePort=$(value_of "$vote" --port 8004)
events=$(value_of "$vote" --events 8005)
state=$(value_of "$vote" --state "")

[ "$(value_of "$node" --state "")" = "$state" ]; check "the node's --state is the vote service's and the executor's ($state)" $?
[ "$(value_of "$node" --spool "")" = "$(value_of "$replay" --blocks "")" ]; check "the node's --spool is the executor's --blocks" $?
[ "$(value_of "$node" --vote-port "")" = "$votePort" ]; check "the node's --vote-port is the vote service's --port ($votePort)" $?
[ "$(value_of "$replay" --votes "")" = "$events" ]; check "the executor's --votes is the vote service's --events ($events)" $?

# the executor as its unit runs it, beside a listener on the events port
$B snapshot --file tests/snapshots/snapshot-444-*.tar.zst --accounts $W/state --one-process --workers 1 \
  --nodes 127.0.0.1:9 > $W/load.out 2>&1
mkdir $W/spool
cmd=$(echo "$replay" | sed -e 's|^/usr/local/bin/leansol|'$B'|' -e "s|/var/lib/leansol|$W|g")
python3 - $events > $W/heard.out <<'EOF' &
import socket, sys
s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
s.bind(('127.0.0.1', int(sys.argv[1])))
s.settimeout(12)
n = 0
try:
    while True:
        s.recv(2048)
        n += 1
except socket.timeout:
    pass
print(n)
EOF
listener=$!
sleep 1
timeout -s INT 8 $cmd > $W/replay.out 2>&1
wait $listener
heard=$(cat $W/heard.out)
[ "${heard:-0}" -gt 0 ]; check "the executor, run as its unit runs it, tells 127.0.0.1:$events ($heard datagrams)" $?
ls $W/state/replay/signers-*.bin > /dev/null 2>&1; check "it writes the validators where the vote service reads them ($state/replay/signers-EPOCH.bin)" $?

echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
