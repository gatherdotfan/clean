#!/usr/bin/env bash
# =================================================================================================
#  A private Alpenglow cluster on loopback: one Agave validator and this client, in a network
#  namespace that has nothing but `lo`. Nothing here can reach another machine.
# =================================================================================================
#
#   deploy/local/cluster.sh netns      # make the namespace (once per boot) and check it has no way out
#   deploy/local/cluster.sh genesis    # keys, and a genesis like mainnet's (see below); wipes nothing
#   deploy/local/cluster.sh agave      # start the Agave validator
#   deploy/local/cluster.sh node       # start this client's node (gossip, shreds, repair, TPU)
#   deploy/local/cluster.sh snapshot   # load the validator's newest snapshot into a store of ours (and,
#                                      # with INCREMENTAL set, the newest incremental snapshot on it)
#   deploy/local/cluster.sh node       # again: the node restarts with the store (the leader schedule)
#   deploy/local/cluster.sh replay     # execute the chain from it, block by block (`replay --live`)
#   deploy/local/cluster.sh vote       # this client's vote service, sending (it has stake)
#   deploy/local/cluster.sh transfer   # a few transfers through Agave's RPC, for blocks with transactions
#   deploy/local/cluster.sh load       # transfers at RATE a second (1000) for LOAD_SECONDS (60), to this
#                                      # node's TPU over QUIC and to Agave's RPC (`leansol load`)
#   deploy/local/cluster.sh status     # one screen: slots, blocks, bank hashes, votes
#   deploy/local/cluster.sh stop       # stop everything started here
#
# The genesis is made to look like mainnet's to this client, which implements mainnet's rules:
#  - Alpenglow from the first slot;
#  - every feature Agave knows on, except those lib/Solana/Features.lean lists as not on mainnet;
#  - 64 ticks of 3.125 ms a slot, so slots are 200 ms from slot 0, as on mainnet (where a feature
#    made them so; a feature turned on at genesis takes effect only from epoch 1, 432,000 slots on).
#    Mainnet's genesis made them 400 ms, which the client assumes unless told otherwise: the replay
#    is given this genesis (--genesis), for the time slots took before the feature took effect;
#  - epochs of 432,000 slots and a fee of 5,000 lamports a signature, as on mainnet (and as this
#    client assumes: lib/Solana/VoteService.lean, client/RunReplay.lean);
#  - two validators: Agave's with 9/10 of the stake and this client's with 1/10, so the cluster
#    makes progress with Agave alone and this client's votes count without being needed.
#
# Settings (environment): AGAVE (the directory of agave-validator, solana-genesis, solana-keygen and
# solana, built from Agave's source: deploy/local/build-agave.sh), AGAVE_SRC (that source: genesis
# reads which features it knows; default $AGAVE/../../agave-4.3.2), DATA (/var/tmp/lc-local; keep it
# on a disk the validator can use), SPOOL (where the node saves blocks; default $DATA/spool),
# SPOOL_MIN_FREE (GB kept free on the spool's disk, below which the node saves no blocks and says so;
# default 2, as a test VM's disk is small), NS (lcnet), INCREMENTAL (slots between incremental snapshots,
# as mainnet's validators make them; unset, the validator makes only full snapshots, every 100 slots),
# FULL_EVERY (with INCREMENTAL: slots between full snapshots, default 1000), FLH (1: fast leader handover on
# from genesis, which mainnet does not have yet; needs an Agave that knows it, 4.4 or later), PASS_OVER_THIRD
# (set: `replay --pass-over-third`, so that Agave, leading after this client, has to switch parents), TICK_US
# (microseconds a tick, 3125 by default: 12500 makes slots of 800 ms, which gives a slow machine's leader,
# an emulated one for instance, time to make its blocks before Agave's timeouts skip them), WORKERS (the
# executor's, default 2), and NODE_ARGS, REPLAY_ARGS, VOTE_ARGS, AGAVE_ARGS: more options for each (for
# instance `NODE_ARGS=--trace-blocks REPLAY_ARGS=--timing VOTE_ARGS=--timing`, for where a slot's time goes:
# deploy/local/latency.py reads those lines).
set -uo pipefail

REPO=$(cd "$(dirname "$0")/../.." && pwd)
BIN="$REPO/build/leansol"
AGAVE=${AGAVE:?set AGAVE to the directory with agave-validator, solana-genesis, solana-keygen, solana}
DATA=${DATA:-/var/tmp/lc-local}
SPOOL=${SPOOL:-$DATA/spool}
NS=${NS:-lcnet}
GOSSIP=8000; RPC=8899; NODE_PORT=9001; TPU_PORT=9007; VOTE_PORT=9004; EVENTS_PORT=9005; METRICS=127.0.0.1:9184

mkdir -p "$DATA/run" || exit 1
# Keep the queue on tmpfs, with one name per cluster run directory.
RING=$(stat -Lc '/dev/shm/lc-local-tx-%d-%i' "$DATA/run") || exit 1
say() { printf '%s %s\n' "$(date -u +%T)" "$*"; }
in_ns() {  # runs a command as this user in the namespace, once the namespace is checked to have no way out
  cmd_netns > /dev/null || exit 1
  sudo ip netns exec "$NS" sudo -u "$(id -un)" env HOME="$HOME" PATH="$PATH" "$@"
}
started() {  # started NAME CMD...: runs CMD in the namespace, in the background, its log in run/NAME.log
  local name=$1 pid status=0; shift
  setsid "$0" _in_ns "$@" >> "$DATA/run/$name.log" 2>&1 < /dev/null &
  pid=$!
  sleep 1
  if ! kill -0 "$pid" 2>/dev/null; then
    wait "$pid" || status=$?
    say "$name exited during startup (status $status, log $DATA/run/$name.log)" >&2
    return "$((status == 0 ? 1 : status))"
  fi
  echo "$pid" > "$DATA/run/$name.pid"
  say "$name started (log $DATA/run/$name.log)"
}
key_json() { echo "$DATA/keys/$1.json"; }
pubkey() { "$AGAVE/solana-keygen" pubkey "$(key_json "$1")"; }

cmd_netns() {
  ip netns list 2>/dev/null | grep -qw "$NS" || sudo ip netns add "$NS"
  sudo ip netns exec "$NS" ip link set lo up
  local links routes
  links=$(sudo ip netns exec "$NS" ip -o link | awk -F': ' '{print $2}' | tr '\n' ' ')
  routes=$(sudo ip netns exec "$NS" sh -c 'ip route; ip -6 route' | wc -l)
  [ "$links" = "lo " ] || { say "netns $NS has links besides lo: $links"; exit 1; }
  [ "$routes" -le 1 ] || { say "netns $NS has routes:"; sudo ip netns exec "$NS" ip route; exit 1; }
  if sudo ip netns exec "$NS" timeout 5 bash -c 'exec 3<>/dev/tcp/1.1.1.1/443' 2>/dev/null; then
    say "netns $NS reached 1.1.1.1: refusing"; exit 1
  fi
  say "netns $NS: only lo, no routes, 1.1.1.1:443 unreachable"
}

cmd_genesis() {
  [ -f "$AGAVE_SRC/feature-set/src/lib.rs" ] || { say "set AGAVE_SRC to Agave's source"; exit 1; }
  [ ! -e "$DATA/ledger" ] || { say "$DATA/ledger exists: move it aside for a new cluster"; exit 1; }
  mkdir -p "$DATA/keys"
  for k in agave agave-vote agave-stake ours ours-vote ours-stake faucet; do
    [ -f "$(key_json $k)" ] || "$AGAVE/solana-keygen" new --no-bip39-passphrase --silent -o "$(key_json $k)"
  done
  # this client's identity file is the keypair's 32-byte seed
  python3 -c "import json,sys; open(sys.argv[2],'wb').write(bytes(json.load(open(sys.argv[1]))[:32]))" \
    "$(key_json ours)" "$DATA/keys/ours.key"
  chmod 600 "$DATA/keys/ours.key"
  local bls_agave bls_ours
  bls_agave=$("$AGAVE/solana-keygen" bls_pubkey "$(key_json agave)")
  bls_ours=$("$AGAVE/solana-keygen" bls_pubkey "$(key_json ours)")
  cat > "$DATA/keys/validators.yml" <<EOF
validator_accounts:
  - balance_lamports: 10000000000
    stake_lamports: 100000000000000
    identity_account: $(pubkey ours)
    vote_account: $(pubkey ours-vote)
    stake_account: $(pubkey ours-stake)
    bls_pubkey: $bls_ours
EOF
  # the features this client knows mainnet has not turned on, and those it has no rules for (`later`), as far
  # as this Agave knows them too; with FLH=1,
  # not Alpenglow's fast leader handover (whichever key this Agave has for it: Features.lean knows both), which
  # mainnet has not turned on either, so that the cluster's leaders switch parents as Agave's do once it is on
  local off=() id flh
  flh=$(sed -n '/pub mod alpenglow_fast_leader_handover/,/}/p' "$AGAVE_SRC/feature-set/src/lib.rs" | grep -oE 'declare_id!\("[^"]+"' | cut -d'"' -f2)
  for id in $(sed -n -e '/^def ids/,/]/p' -e '/^def later/,/]/p' "$REPO/lib/Solana/Features.lean" | grep -oE '"[1-9A-HJ-NP-Za-km-z]{32,44}"' | tr -d '"'); do
    [ "${FLH:-0}" = 1 ] && [ "$id" = "$flh" ] && continue
    if grep -rq "declare_id!(\"$id\")" "$AGAVE_SRC/feature-set/src/lib.rs" 2>/dev/null; then off+=(--deactivate-feature "$id"); fi
  done
  if [ "${FLH:-0}" = 1 ]; then
    grep -q "\"$flh\"" "$REPO/lib/Solana/Features.lean" || { say "this Agave's fast leader handover, $flh, is not among Features.lean's keys"; exit 1; }
    say "fast leader handover on from genesis ($flh)"
  elif [ -n "$flh" ] && ! grep -q "\"$flh\"" "$REPO/lib/Solana/Features.lean"; then
    off+=(--deactivate-feature "$flh")
  fi
  say "deactivating $(( ${#off[@]} / 2 )) features"
  "$AGAVE/solana-genesis" --ledger "$DATA/ledger" --cluster-type development --alpenglow \
    --bootstrap-validator "$(pubkey agave)" "$(pubkey agave-vote)" "$(pubkey agave-stake)" \
    --bootstrap-validator-bls-pubkey "$bls_agave" \
    --bootstrap-validator-stake-lamports 900000000000000 \
    --validator-accounts-file "$DATA/keys/validators.yml" \
    --faucet-pubkey "$(pubkey faucet)" --faucet-lamports 500000000000000000 \
    --ticks-per-slot 64 --target-tick-duration "${TICK_US:-3125}" --hashes-per-tick sleep --slots-per-epoch 432000 \
    --target-lamports-per-signature 5000 --target-signatures-per-slot 0 \
    "${off[@]}" | tail -25
}

cmd_agave() {
  local snapshots=(--full-snapshot-interval-slots 100 --no-incremental-snapshots)
  [ -n "${INCREMENTAL:-}" ] && snapshots=(--full-snapshot-interval-slots "${FULL_EVERY:-1000}" --snapshot-interval-slots "$INCREMENTAL")
  started agave "$AGAVE/agave-validator" --identity "$(key_json agave)" --vote-account "$(pubkey agave-vote)" \
    --ledger "$DATA/ledger" --bind-address 127.0.0.1 --gossip-port $GOSSIP --rpc-port $RPC \
    --dynamic-port-range 8100-8400 --allow-private-addr --no-port-check --no-os-network-limits-test \
    "${snapshots[@]}" --limit-ledger-size 50000000 \
    --no-wait-for-vote-to-start-leader --no-xdp --full-rpc-api --log "$DATA/run/agave-validator.log" ${AGAVE_ARGS:-}
}

cmd_node() {  # (again after `snapshot`: it stops the node that runs and starts one with the store)
  local pid
  if [ -f "$DATA/run/node.pid" ] && pid=$(cat "$DATA/run/node.pid") && kill -0 "$pid" 2>/dev/null; then
    sudo kill -TERM -- "-$pid"
    while kill -0 "$pid" 2>/dev/null; do sleep 1; done
    say "node stopped"
  fi
  mkdir -p "$SPOOL"
  local state=()
  [ -d "$DATA/state" ] && state=(--state "$DATA/state")
  started node "$BIN" --plain --entrypoint 127.0.0.1:$GOSSIP --identity "$DATA/keys/ours.key" \
    --port $NODE_PORT --tvu-port $NODE_PORT --metrics $METRICS --spool "$SPOOL" --spool-min-free "${SPOOL_MIN_FREE:-2}" \
    --tpu-port $TPU_PORT --transactions "$RING" --vote-port $VOTE_PORT "${state[@]}" ${NODE_ARGS:-}
}

cmd_snapshot() {
  in_ns "$BIN" snapshot --from 127.0.0.1:$RPC --accounts "$DATA/state" --nodes $METRICS --workers 4 --replace || exit 1
  [ -n "${INCREMENTAL:-}" ] || return 0
  # the newest incremental snapshot the validator has on the full one just loaded (if it has made a newer
  # full snapshot meanwhile, its incrementals are built on that one, and the store stays at the full one)
  in_ns "$BIN" snapshot --incremental-url http://127.0.0.1:$RPC --accounts "$DATA/state" --nodes $METRICS
}

cmd_replay() {
  started replay "$BIN" replay --state "$DATA/state" --blocks "$SPOOL" --live --node $METRICS \
    --transactions "$RING" --votes $EVENTS_PORT --identity "$DATA/keys/ours.key" --workers "${WORKERS:-2}" \
    --genesis "$DATA/ledger/genesis.bin" ${PASS_OVER_THIRD:+--pass-over-third} ${REPLAY_ARGS:-}
}

cmd_vote() {
  started vote "$BIN" vote --identity "$DATA/keys/ours.key" --vote-account "$(pubkey ours-vote)" \
    --state "$DATA/state" --node $METRICS --port $VOTE_PORT --events $EVENTS_PORT ${VOTE_ARGS:-}
}

cmd_transfer() {
  local to i status=0
  to=$(pubkey ours)
  for i in 1 2 3 4 5; do
    in_ns "$AGAVE/solana" -u http://127.0.0.1:$RPC transfer --from "$(key_json faucet)" \
      --fee-payer "$(key_json faucet)" "$to" "0.0$i" --allow-unfunded-recipient 2>&1 | sed -nE '/Signature|rror/p' || status=1
  done
  return "$status"
}

cmd_load() {
  [ -f "$DATA/keys/faucet.key" ] || python3 -c "import json,sys; open(sys.argv[2],'wb').write(bytes(json.load(open(sys.argv[1]))[:32]))" \
    "$(key_json faucet)" "$DATA/keys/faucet.key" || exit 1
  chmod 600 "$DATA/keys/faucet.key"
  in_ns "$BIN" load --payer "$DATA/keys/faucet.key" --tpu 127.0.0.1:$TPU_PORT --rpc 127.0.0.1:$RPC \
    --rate "${RATE:-1000}" --seconds "${LOAD_SECONDS:-60}" ${LOAD_ARGS:-}
}

cmd_status() {
  local rpc='{"jsonrpc":"2.0","id":1,"method":"getSlot","params":[{"commitment":"finalized"}]}'
  local slot status=0
  if slot=$(in_ns curl -fsS -H 'content-type: application/json' -d "$rpc" http://127.0.0.1:$RPC |
      grep -oE '"result"[[:space:]]*:[[:space:]]*[0-9]+' | grep -oE '[0-9]+$'); then
    say "agave finalized slot: $slot"
  else
    say "cannot read the finalized slot from Agave" >&2
    status=1
  fi
  [ -f "$DATA/run/node.log" ] && say "node: $(tail -1 "$DATA/run/node.log" | cut -c1-220)"
  if [ -f "$DATA/run/replay.log" ]; then
    # (live, it says each block's hash only when it differs; the summary lines count the ones that match)
    say "replay: $(grep -E '^slot [0-9]+: [0-9]+ blocks executed' "$DATA/run/replay.log" | tail -1)"
    say "replay: $(grep -cE '\(differs\)|differs from' "$DATA/run/replay.log") bank hashes differed; $(grep -cE '^slot [0-9]+: led' "$DATA/run/replay.log") blocks led"
  fi
  [ -f "$DATA/run/vote.log" ] && say "vote: $(grep -E '^root' "$DATA/run/vote.log" | tail -1 | cut -c1-300)"
  return "$status"
}

cmd_stop() {  # TERM, to each one's process group: none handles INT, and a script's background jobs ignore it
  local name pid failed=0
  for name in vote replay node agave; do
    [ -f "$DATA/run/$name.pid" ] || continue
    pid=$(cat "$DATA/run/$name.pid")
    if kill -0 "$pid" 2>/dev/null; then
      if sudo kill -TERM -- "-$pid"; then say "$name stopped"; else failed=1; fi
    fi
  done
  [ "$failed" -eq 0 ] || return 1
  rm -f -- "$RING"
}

AGAVE_SRC=${AGAVE_SRC:-$(cd "$AGAVE/../../agave-4.3.2" 2>/dev/null && pwd)}
case "${1:-}" in
  _in_ns) shift; in_ns "$@" ;;
  netns|genesis|agave|node|snapshot|replay|vote|transfer|load|status|stop) "cmd_$1" ;;
  *) sed -n '7,21p' "$0"; exit 1 ;;
esac
