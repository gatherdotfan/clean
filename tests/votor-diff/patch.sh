#!/bin/sh
# Makes build/votor-diff/agave-votor-4.3.2: Agave's votor crate exactly as crates.io publishes it, with
# a few items made visible to the rest of the crate (nothing else in Agave's code is changed) and the
# harness (harness.rs) added as one more module, so that it can drive Agave's own event handler,
# consensus pool, stake counters and timers. Each change must apply exactly once, or this stops.
set -eu
cd "$(dirname "$0")/../.."
out=build/votor-diff/agave-votor-4.3.2
cargo fetch --quiet --manifest-path tests/votor-diff/upstream/Cargo.toml
src=$(ls -d "${CARGO_HOME:-$HOME/.cargo}"/registry/src/*/agave-votor-4.3.2 | head -1)
[ -f "$src/src/event_handler.rs" ] || { echo "patch.sh: agave-votor 4.3.2 not in the cargo registry"; exit 1; }
# the copy is made again from the registry each time (over the last one), then changed
mkdir -p "$out"
cp -R "$src/." "$out/"
chmod -R u+w "$out"
# widen FILE OLD NEW: OLD (a whole line) must occur once in FILE
widen() {
  n=$(grep -cxF -- "$2" "$out/src/$1" || true)
  [ "$n" = 1 ] || { echo "patch.sh: expected one line '$2' in $1, found $n"; exit 1; }
  awk -v old="$2" -v new="$3" '$0 == old { print new; next } { print }' "$out/src/$1" > "$out/src/$1.new"
  mv "$out/src/$1.new" "$out/src/$1"
}
widen event_handler.rs 'mod stats;' 'pub(crate) mod stats;'
widen event_handler.rs 'struct LocalContext {' 'pub(crate) struct LocalContext {'
widen event_handler.rs '    fn handle_event(' '    pub(crate) fn handle_event('
widen event_handler.rs 'enum EventLoopError {' 'pub(crate) enum EventLoopError {'
widen timer_manager.rs 'mod timers;' 'pub(crate) mod timers;'
widen timer_manager.rs '    timers: Arc<PlRwLock<Timers>>,' '    pub(crate) timers: Arc<PlRwLock<Timers>>,'
widen timer_manager/timers.rs 'pub(super) struct Timers {' 'pub(crate) struct Timers {'
widen timer_manager/timers.rs 'enum TimerState {' 'pub(crate) enum TimerState {'
widen timer_manager/timers.rs '    timers: HashMap<Slot, TimerState>,' '    pub(crate) timers: HashMap<Slot, TimerState>,'
widen timer_manager/timers.rs '    pub(super) fn new(delta_timeout: Duration) -> Self {' '    pub(crate) fn new(delta_timeout: Duration) -> Self {'
widen timer_manager/timers.rs '    pub(super) fn set_timeouts(' '    pub(crate) fn set_timeouts('
widen timer_manager/timers.rs '    pub(super) fn progress(&mut self, now: Instant) -> (Option<Instant>, Vec<VotorEvent>) {' '    pub(crate) fn progress(&mut self, now: Instant) -> (Option<Instant>, Vec<VotorEvent>) {'
widen consensus_pool.rs 'mod slot_stake_counters;' 'pub(crate) mod slot_stake_counters;'
widen consensus_pool.rs 'mod stats;' 'pub(crate) mod stats;'
widen consensus_pool/slot_stake_counters.rs '    pub(super) fn add_vote(' '    pub(crate) fn add_vote('
widen consensus_pool/stats.rs 'pub(super) struct ConsensusPoolStats {' 'pub(crate) struct ConsensusPoolStats {'
cp tests/votor-diff/harness.rs "$out/src/diff_harness.rs"
printf '\n#[cfg(feature = "diff-harness")]\npub mod diff_harness;\n' >> "$out/src/lib.rs"
# the harness's feature, and the one crate it names that Agave's votor does not (for ClusterInfo::new)
awk '{ print } $0 == "[features]" { print "diff-harness = [\"dev-context-only-utils\", \"dep:solana-net-utils\"]" }' \
  "$out/Cargo.toml" > "$out/Cargo.toml.new"
printf '\n[dependencies.solana-net-utils]\nversion = "=4.3.2"\noptional = true\n' >> "$out/Cargo.toml.new"
mv "$out/Cargo.toml.new" "$out/Cargo.toml"
