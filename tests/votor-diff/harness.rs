//! Agave's votor on scenarios, as a trace for `tests/votor_diff.lean` to play to `Voter`.
//!
//! This module is not Agave's: `tests/votor-diff/patch.sh` adds it to a copy of the agave-votor 4.3.2
//! crate so that it can call what the crate keeps to itself. What decides the votes is Agave's own
//! code, unchanged: `EventHandler::handle_event` (with its vote history, pending blocks, rooting and
//! the "missing parent ready" rule), `ConsensusPool` for certificates (its parent-ready tracker and
//! the events each certificate gives), `SlotStakeCounters` for the safe-to-notar and safe-to-skip
//! events, and the skip timers (`Timers`). What the harness does in place of the threads and channels
//! that join them in a validator, in one fixed order:
//!
//! * the validator starts from the genesis block, given the zero id (`Voter`'s root has an id; a
//!   genesis bank has none, and Agave's "missing parent ready" rule then cannot name its parent);
//! * as Agave's event loop does, events at or below the root are dropped before the handler;
//! * a block is replayed here: a bank on its parent's, frozen, with the block's id (as Agave's tests
//!   make them), then `VotorEvent::Block`;
//! * a certificate goes to the pool (`add_pool_msg`) the first time only, as the client's vote service
//!   passes one on to `Voter` only the first time, and the events it gives go to the handler;
//! * votes heard from others go to the slot's stake counters as the vote pool would add them (the stake
//!   for each vote so far), and so do this validator's own votes, one at a time, each once the handler
//!   is done with the events before it;
//! * an intrawindow block found safe to notarize waits, as the pool service has it wait, until it has
//!   been replayed here and its parent has a notar-fallback certificate or a stronger one;
//! * time is virtual, in milliseconds: the timers are set when the handler sets them (the handler's
//!   own timer thread never runs: its timers are read and cleared after each event) and fire at the
//!   ticks of the scenario;
//! * a standstill (no finalization for a while) is an event of the scenario, for the highest
//!   finalized slot the pool knows.
//!
//! The random scenarios keep to what a cluster can show: a block's id names its parent, so a block
//! has one parent whenever it comes; the blocks made final lie on one chain; no slot is both final and
//! skipped, and no two blocks of a slot are notarized.
//!
//! Each step of a scenario prints the event as `Voter` takes it (`start NOW SLOT_MS`, `B slot variant
//! parent-slot parent-variant`, `C kind slot variant`, `W slot total skip n (variant stake)*`, `X
//! final`, `T now`); a `+W` line for each vote of its own that reached its stake counters (the slot's
//! stake, told again); and `=` and what Agave did in the step: the votes it cast (`kind/slot` or
//! `kind/slot/variant`, kinds numbered as the messages are: 1 notarize, 2 finalize, 3 skip, 4
//! notarize-fallback, 5 skip-fallback) and a new root (`R/slot/variant`). Block `variant` of `slot` has
//! the id `slot ‖ variant ‖ 0^16` (little-endian), so slot 0's block has the zero id.
//!
//! `votor-diff cases` prints the hand-written scenarios, `votor-diff random SEED COUNT EVENTS` random
//! ones, `votor-diff fixture` what tests/votor/agave.txt holds. With `VOTOR_DIFF_DEBUG` set, each event
//! to the handler is printed to stderr.

use {
    crate::{
        consensus_pool::{
            ConsensusPool, slot_stake_counters::SlotStakeCounters, stats::ConsensusPoolStats,
        },
        consensus_pool_service::PoolMessage,
        event::{CompletedBlock, LatestSwitchRequest, VotorEvent},
        event_handler::{EventHandler, LocalContext, stats::EventHandlerStats},
        root_utils::{self, RootContext},
        slot_clock::SharedAlpenglowSlotClock,
        timer_manager::{TimerManager, timers::Timers},
        vote_history::VoteHistory,
        vote_history_storage::FileVoteHistoryStorage,
        voting_service::BLSOp,
        voting_utils::VotingContext,
        votor::SharedContext,
        common::DELTA_TIMEOUT,
    },
    agave_votor_messages::{
        certificate::{Certificate, CertificateType},
        consensus_message::Block,
        migration::MigrationStatus,
        vote::Vote,
    },
    crossbeam_channel::{Receiver, Sender, bounded},
    parking_lot::RwLock as PlRwLock,
    solana_bls_signatures::signature::Signature as BLSSignature,
    solana_clock::Slot,
    solana_gossip::{cluster_info::ClusterInfo, contact_info::ContactInfo},
    solana_hash::Hash,
    solana_keypair::Keypair,
    solana_ledger::{
        blockstore::Blockstore, blockstore_options::BlockstoreOptions,
        leader_schedule_cache::LeaderScheduleCache,
    },
    solana_net_utils::SocketAddrSpace,
    solana_pubkey::Pubkey,
    solana_runtime::{
        bank::{Bank, BankTestConfig, SlotLeader},
        bank_forks::BankForks,
        bank_forks_controller::{BankForksController, BankForksControllerError},
        genesis_utils::{ValidatorVoteKeypairs, create_genesis_config_with_alpenglow_vote_accounts},
        installed_scheduler_pool::BankWithScheduler,
    },
    solana_signer::Signer,
    solana_streamer::evicting_sender::EvictingSender,
    std::{
        collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque},
        fmt::Write as _,
        num::NonZero,
        path::{Path, PathBuf},
        sync::{Arc, RwLock, atomic::AtomicBool},
        time::{Duration, Instant},
    },
};

/// The stake of all validators as the counters weigh it, and this validator's share.
const TOTAL: u64 = 1000;
const MINE: u64 = 100;

/// Block `variant` of `slot`.
fn id_of(slot: Slot, variant: u64) -> Hash {
    let mut b = [0u8; 32];
    b[0..8].copy_from_slice(&slot.to_le_bytes());
    b[8..16].copy_from_slice(&variant.to_le_bytes());
    Hash::new_from_array(b)
}

fn variant_of(h: &Hash) -> u64 {
    let b = h.to_bytes();
    u64::from_le_bytes(b[8..16].try_into().unwrap())
}

fn genesis() -> Block {
    Block { slot: 0, block_id: Hash::default() }
}

/// What is set up once for every scenario: the ledger and the genesis of a cluster of ten.
struct World {
    dir: PathBuf,
    blockstore: Arc<Blockstore>,
    genesis: solana_runtime::genesis_utils::GenesisConfigInfo,
    node: Keypair,
    vote: Keypair,
}

impl World {
    fn new(dir: &Path) -> World {
        std::fs::create_dir_all(dir.join("vote-history")).unwrap();
        std::fs::create_dir_all(dir.join("bank-hash-details")).unwrap();
        let keypairs = (0..10u8)
            .map(|i| {
                ValidatorVoteKeypairs::new(
                    Keypair::new_from_array([3 * i + 1; 32]),
                    Keypair::new_from_array([3 * i + 2; 32]),
                    Keypair::new_from_array([3 * i + 3; 32]),
                )
            })
            .collect::<Vec<_>>();
        let stakes = (0..keypairs.len()).rev().map(|i| 100 + i as u64).collect::<Vec<_>>();
        let genesis =
            create_genesis_config_with_alpenglow_vote_accounts(1_000_000_000, &keypairs, stakes);
        let blockstore = Arc::new(
            Blockstore::open_with_options(&dir.join("ledger"), BlockstoreOptions::default_for_tests())
                .unwrap(),
        );
        World {
            dir: dir.to_path_buf(),
            blockstore,
            genesis,
            node: keypairs[0].node_keypair.insecure_clone(),
            vote: keypairs[0].vote_keypair.insecure_clone(),
        }
    }
}

/// As Agave's own tests root banks.
struct DirectBankForksController {
    my_pubkey: Pubkey,
    bank_forks: Arc<RwLock<BankForks>>,
    blockstore: Arc<Blockstore>,
    leader_schedule_cache: Arc<LeaderScheduleCache>,
    drop_bank_sender: Sender<Vec<BankWithScheduler>>,
}

impl BankForksController for DirectBankForksController {
    fn insert_bank(&self, bank: Bank) -> Result<BankWithScheduler, BankForksControllerError> {
        Ok(self.bank_forks.write().unwrap().insert(bank))
    }

    fn enqueue_set_root(&self, new_root: Block) {
        let new_root = new_root.slot;
        root_utils::check_and_handle_new_root(
            new_root,
            new_root,
            None,
            Some(new_root),
            &None,
            &self.drop_bank_sender,
            &self.blockstore,
            &self.leader_schedule_cache,
            &self.bank_forks,
            None,
            &self.my_pubkey,
            |_| {},
        );
    }

    fn clear_bank(&self, slot: Slot) -> Result<(), BankForksControllerError> {
        self.bank_forks.write().unwrap().clear_bank(slot, false);
        Ok(())
    }
}

/// One validator running Agave's votor, and the trace of what it was told and did.
struct Node {
    bank_forks: Arc<RwLock<BankForks>>,
    timer_manager: PlRwLock<TimerManager>,
    shared: SharedContext,
    voting: VotingContext,
    root: RootContext,
    local: LocalContext,
    pool: ConsensusPool,
    pool_stats: ConsensusPoolStats,
    /// virtual time: `base` is time 0
    base: Instant,
    now: u64,
    timers: Timers,
    counters: BTreeMap<Slot, SlotStakeCounters>,
    /// the stake heard for each block of a slot (by variant) and to skip it, from others
    heard: BTreeMap<Slot, (BTreeMap<u64, u64>, u64)>,
    /// this validator's own votes as the counters have them: the block voted for, and a skip
    own: BTreeMap<Slot, (Option<u64>, bool)>,
    /// found safe to notarize, not yet taken up by the pool service; and those it waits on
    pending: Vec<Block>,
    waiting: HashSet<Block>,
    /// blocks replayed here, and their parents
    held: HashMap<Block, Block>,
    /// certificates told already
    certs: HashSet<(u8, Slot, u64)>,
    last_root: Slot,
    /// the line being made, and the trace
    acts: Vec<String>,
    out: String,
    _keep: (
        Receiver<BLSOp>,
        Receiver<crate::commitment::CommitmentAggregationData>,
        Receiver<agave_votor_messages::consensus_message::VoteMessage>,
        Receiver<agave_bls_sigverify::rewards::RewardInput>,
        Receiver<Vec<BankWithScheduler>>,
        agave_votor_messages::metric_types::ConsensusMetricsEventReceiver,
        Receiver<crate::event::LeaderWindowInfo>,
        crate::event::RepairEventReceiver,
        Receiver<VotorEvent>,
    ),
}

impl Node {
    fn new(world: &World, now: u64) -> Node {
        let (bls_sender, bls_receiver) = bounded(1 << 16);
        let (commitment_sender, commitment_receiver) = bounded(1 << 16);
        let (own_vote_sender, own_vote_receiver) = EvictingSender::new_bounded(1024);
        let (reward_sender, reward_receiver) = bounded(1 << 16);
        let (drop_bank_sender, drop_bank_receiver) = bounded(1 << 16);
        let (event_sender, event_receiver) = bounded(1024);
        let (consensus_metrics_sender, consensus_metrics_receiver) = bounded(1 << 16);
        let (leader_window_info_sender, leader_window_info_receiver) = bounded(1024);
        let (repair_event_sender, repair_event_receiver) = bounded(1 << 16);

        let mut config = BankTestConfig::default();
        config.accounts_db_config.bank_hash_details_dir = world.dir.join("bank-hash-details");
        let bank0 =
            Bank::new_with_paths_for_tests(&world.genesis.genesis_config, Some(config), vec![], None);
        // the root's block has an id, as `Voter`'s root has (the zero id, as Agave takes a missing one
        // to be): a genesis bank has none, and Agave's rule for a final block held here with nothing
        // ready in its window ("add_missing_parent_ready") cannot then name its parent
        bank0.set_block_id(Some(Hash::default()));
        let bank_forks = BankForks::new_rw_arc(bank0);
        let cluster_info = Arc::new(ClusterInfo::new(
            ContactInfo::new_localhost(&world.node.pubkey(), 0),
            Arc::new(world.node.insecure_clone()),
            SocketAddrSpace::Unspecified,
        ));
        // its thread stops at once: the timers are kept here, in virtual time
        let timer_manager = PlRwLock::new(TimerManager::new(
            cluster_info.clone(),
            event_sender,
            Arc::new(AtomicBool::new(true)),
            Arc::default(),
            Arc::new(MigrationStatus::default()),
        ));
        let leader_schedule_cache =
            Arc::new(LeaderScheduleCache::new_from_bank(&bank_forks.read().unwrap().root_bank()));
        let controller = Arc::new(DirectBankForksController {
            my_pubkey: world.node.pubkey(),
            bank_forks: bank_forks.clone(),
            blockstore: world.blockstore.clone(),
            leader_schedule_cache: leader_schedule_cache.clone(),
            drop_bank_sender,
        });
        let storage = Arc::new(FileVoteHistoryStorage::new(world.dir.join("vote-history")));
        let shared = SharedContext {
            cluster_info: cluster_info.clone(),
            alpenglow_slot_clock: SharedAlpenglowSlotClock::default(),
            bank_forks: bank_forks.clone(),
            vote_history_storage: storage.clone(),
            leader_window_info_sender,
            blockstore: world.blockstore.clone(),
            highest_parent_ready: Arc::new(RwLock::default()),
            repair_event_sender,
            latest_switch_request: LatestSwitchRequest::default(),
        };
        let mut vote_history = VoteHistory::new(world.node.pubkey(), 0);
        vote_history.initialize_genesis(Block::default());
        let voting = VotingContext {
            cluster_info: cluster_info.clone(),
            identity_keypair: Arc::new(world.node.insecure_clone()),
            sharable_banks: bank_forks.read().unwrap().sharable_banks(),
            vote_history,
            bls_sender,
            commitment_sender,
            vote_account_pubkey: world.vote.pubkey(),
            wait_to_vote_slot: None,
            authorized_voter_keypairs: Arc::new(RwLock::new(vec![Arc::new(world.vote.insecure_clone())])),
            vote_history_storage: storage,
            derived_bls_keypairs: HashMap::new(),
            own_vote_sender,
            own_reward_sender: reward_sender,
            consensus_metrics_sender,
            leader_schedule: leader_schedule_cache,
        };
        let root = RootContext { bank_notification_sender: None, bank_forks_controller: controller };
        let local = LocalContext {
            my_pubkey: world.node.pubkey(),
            genesis_block: Block::default(),
            pending_blocks: BTreeMap::new(),
            finalized_blocks: BTreeSet::new(),
            received_shred: BTreeSet::new(),
            stats: EventHandlerStats::default(),
            standstill_slot: None,
        };
        let pool = ConsensusPool::new(
            cluster_info,
            &bank_forks.read().unwrap().root_bank(),
            Arc::default(),
            Arc::new(MigrationStatus::default()),
            (1, genesis()),
        );
        Node {
            bank_forks,
            timer_manager,
            shared,
            voting,
            root,
            local,
            pool,
            pool_stats: ConsensusPoolStats::default(),
            base: Instant::now(),
            now,
            timers: Timers::new(DELTA_TIMEOUT),
            counters: BTreeMap::new(),
            heard: BTreeMap::new(),
            own: BTreeMap::new(),
            pending: vec![],
            waiting: HashSet::new(),
            held: HashMap::new(),
            certs: HashSet::new(),
            last_root: 0,
            acts: vec![],
            out: String::new(),
            _keep: (
                bls_receiver,
                commitment_receiver,
                own_vote_receiver,
                reward_receiver,
                drop_bank_receiver,
                consensus_metrics_receiver,
                leader_window_info_receiver,
                repair_event_receiver,
                event_receiver,
            ),
        }
    }

    fn at(&self, ms: u64) -> Instant {
        self.base + Duration::from_millis(ms)
    }

    fn root_slot(&self) -> Slot {
        self.bank_forks.read().unwrap().root()
    }

    fn highest_finalized(&self) -> Slot {
        self.pool.highest_finalized_slot().map(|s| s.slot()).unwrap_or(self.root_slot())
    }

    /// The bank of block (slot, variant), if it was replayed here and is still in the forks.
    fn bank(&self, slot: Slot, variant: u64) -> Option<Arc<Bank>> {
        let bank = self.bank_forks.read().unwrap().get(slot)?;
        let id = bank.block_id().unwrap_or_default();
        (id == if slot == 0 { Hash::default() } else { id_of(slot, variant) }).then_some(bank)
    }

    fn has_slot(&self, slot: Slot) -> bool {
        self.bank_forks.read().unwrap().get(slot).is_some()
    }

    // --- what the scenario says -------------------------------------------------------------

    /// The validator starts at the genesis block; the slot time is the bank's (`start NOW SLOT_MS`).
    fn start(&mut self) {
        let slot_ms = self.bank_forks.read().unwrap().root_bank().ns_per_slot_at_slot(1) / 1_000_000;
        self.line(format!("start {} {slot_ms}", self.now));
        self.run(vec![VotorEvent::ParentReady { slot: 1, parent_block: genesis() }]);
        self.finish();
    }

    /// Block (slot, variant) on (pslot, pvariant), replayed here, if its parent is.
    fn block(&mut self, slot: Slot, variant: u64, pslot: Slot, pvariant: u64) -> bool {
        if slot <= self.root_slot() || self.has_slot(slot) {
            return false;
        }
        let Some(parent) = self.bank(pslot, pvariant) else { return false };
        let bank = Bank::new_from_parent(parent, SlotLeader::new_unique(), slot);
        bank.set_block_id(Some(id_of(slot, variant)));
        bank.freeze();
        self.bank_forks.write().unwrap().insert(bank);
        let bank = self.bank_forks.read().unwrap().get(slot).unwrap();
        let pid = if pslot == 0 { Hash::default() } else { id_of(pslot, pvariant) };
        assert_eq!(bank.parent_block_id().unwrap_or_default(), pid);
        self.held.insert(Block { slot, block_id: id_of(slot, variant) }, Block { slot: pslot, block_id: pid });
        self.line(format!("B {slot} {variant} {pslot} {pvariant}"));
        self.run(vec![VotorEvent::Block(CompletedBlock { slot, bank })]);
        self.finish();
        true
    }

    /// A certificate: kind as `Voter` numbers them (7 final, 8 fast final, 9 notarized, 10
    /// notar-fallback, 11 skip).
    fn certificate(&mut self, kind: u8, slot: Slot, variant: u64) {
        let block = Block { slot, block_id: id_of(slot, variant) };
        let cert_type = match kind {
            7 => CertificateType::Finalize(slot),
            8 => CertificateType::FinalizeFast(block),
            9 => CertificateType::Notarize(block),
            10 => CertificateType::NotarizeFallback(block),
            _ => CertificateType::Skip(slot),
        };
        let v = if kind == 7 || kind == 11 { 0 } else { variant };
        // a certificate goes on once: Agave's pool drops one it has, and so does the client's vote
        // service before `Voter` (`Pool.certificate`)
        if !self.certs.insert((kind, slot, v)) {
            return;
        }
        self.line(format!("C {kind} {slot} {v}"));
        // no signature is checked here (the pool takes certificates as verified), but a finalization
        // records its signers: one, as Agave's tests have it
        let mut signers = bitvec::vec::BitVec::<u8, bitvec::order::Lsb0>::repeat(false, 1);
        signers.set(0, true);
        let bitmap = solana_signer_store::encode_base2(&signers).unwrap();
        let signature = BLSSignature([0; solana_bls_signatures::BLS_SIGNATURE_AFFINE_SIZE]);
        let cert = Certificate { cert_type, signature, bitmap };
        let root_bank = self.bank_forks.read().unwrap().root_bank();
        let mut events = vec![];
        let _ = self.pool.add_pool_msg(&root_bank, PoolMessage::Certificates(vec![cert]), &mut events);
        self.run(events);
        self.finish();
    }

    /// Stake heard from others: for block `variant` of `slot` (or, `None`, to skip it).
    fn votes(&mut self, slot: Slot, variant: Option<u64>, add: u64) {
        if slot < self.root_slot() {
            return;
        }
        let entry = self.heard.entry(slot).or_default();
        let room = TOTAL - MINE - entry.0.values().sum::<u64>() - entry.1;
        let add = add.min(room);
        if add == 0 {
            return;
        }
        match variant {
            Some(v) => *entry.0.entry(v).or_default() += add,
            None => entry.1 += add,
        }
        let mut events = vec![];
        let weigh = self.count(slot, variant, false, &mut events);
        self.line(weigh);
        self.run(events);
        self.finish();
    }

    fn tick(&mut self, now: u64) {
        self.now = now;
        self.line(format!("T {now}"));
        let (_, events) = self.timers.progress(self.at(now));
        self.run(events);
        self.finish();
    }

    fn standstill(&mut self) {
        let f = self.highest_finalized();
        self.line(format!("X {f}"));
        self.run(vec![VotorEvent::Standstill(f)]);
        self.finish();
    }

    // --- the joints -------------------------------------------------------------------------

    /// A vote into the slot's stake counters, as the vote pool adds it: the stake for that vote so
    /// far. Returns the slot's stake as `Voter.weigh` takes it.
    fn count(&mut self, slot: Slot, variant: Option<u64>, mine: bool, events: &mut Vec<VotorEvent>) -> String {
        let heard = self.heard.get(&slot).cloned().unwrap_or_default();
        let own = self.own.get(&slot).cloned().unwrap_or_default();
        let stake_of = |v: u64| heard.0.get(&v).copied().unwrap_or(0) + if own.0 == Some(v) { MINE } else { 0 };
        let skip = heard.1 + if own.1 { MINE } else { 0 };
        let vote = match variant {
            Some(v) => Vote::new_notarization_vote(Block { slot, block_id: id_of(slot, v) }),
            None => Vote::new_skip_vote(slot),
        };
        let entry = match variant { Some(v) => stake_of(v), None => skip };
        let counters = self
            .counters
            .entry(slot)
            .or_insert_with(|| SlotStakeCounters::new(NonZero::new(TOTAL).unwrap()));
        counters.add_vote(&vote, entry, mine, events, &mut self.pending, &mut self.pool_stats);
        let mut blocks: BTreeSet<u64> = heard.0.keys().copied().collect();
        if let Some(v) = own.0 {
            blocks.insert(v);
        }
        let mut s = format!("W {slot} {TOTAL} {skip} {}", blocks.len());
        for v in blocks {
            let _ = write!(s, " {v} {}", stake_of(v));
        }
        s
    }

    /// Events to the handler, and what follows from them, until nothing more does. The handler takes
    /// every event waiting before this validator's next own vote reaches its counters (as `Voter` is
    /// told of the stake again only after an event is done with); the pool service looks at the blocks
    /// waiting to be found safe once nothing else is left.
    fn run(&mut self, first: Vec<VotorEvent>) {
        let mut queue: VecDeque<VotorEvent> = first.into();
        let mut to_count: VecDeque<(Slot, Option<u64>)> = VecDeque::new();
        loop {
            while let Some(event) = queue.pop_front() {
                // as Agave's event loop: nothing at or below the root reaches the handler
                let ignore = event.should_ignore(self.root_slot().max(self.voting.vote_history.root()));
                if std::env::var_os("VOTOR_DIFF_DEBUG").is_some() {
                    eprintln!("{} {event:?}", if ignore { "ignored" } else { "event" });
                }
                if ignore {
                    continue;
                }
                let ops = EventHandler::handle_event(
                    event,
                    &self.timer_manager,
                    &self.shared,
                    &mut self.voting,
                    &self.root,
                    &mut self.local,
                )
                .unwrap();
                // timers the handler set: the same, in virtual time
                let set: Vec<Slot> = {
                    let tm = self.timer_manager.read();
                    let mut t = tm.timers.write();
                    let mut slots: Vec<Slot> = t.timers.keys().copied().collect();
                    slots.sort();
                    *t = Timers::new(DELTA_TIMEOUT);
                    slots
                };
                let root_bank = self.bank_forks.read().unwrap().root_bank();
                let delta_block = Duration::from_nanos_u128(root_bank.ns_per_slot_at_slot(0));
                for slot in set {
                    self.timers.set_timeouts(slot, self.at(self.now), self.local.standstill_slot, delta_block, delta_block);
                }
                for op in ops {
                    let BLSOp::PushVote { vote } = op else { continue };
                    let vote = vote.vote;
                    let slot = vote.slot();
                    let act = match vote {
                        Vote::Notarize(_) => {
                            let v = variant_of(vote.block_id().unwrap());
                            to_count.push_back((slot, Some(v)));
                            format!("1/{slot}/{v}")
                        }
                        Vote::Finalize(_) => format!("2/{slot}"),
                        Vote::Skip(_) => {
                            to_count.push_back((slot, None));
                            format!("3/{slot}")
                        }
                        Vote::NotarizeFallback(_) => format!("4/{slot}/{}", variant_of(vote.block_id().unwrap())),
                        Vote::SkipFallback(_) => format!("5/{slot}"),
                        Vote::Genesis(_) => format!("6/{slot}"),
                    };
                    self.acts.push(act);
                }
                // a new root: Agave's pool service prunes to it
                let root = self.root_slot();
                if root > self.last_root {
                    self.last_root = root;
                    let id = self.bank_forks.read().unwrap().root_bank().block_id().unwrap_or_default();
                    self.acts.push(format!("R/{root}/{}", variant_of(&id)));
                    self.pool.maybe_prune(root);
                    self.counters = self.counters.split_off(&root);
                    self.pending.retain(|b| b.slot >= root);
                }
            }
            // this validator's next own vote reaches the counters (none older than the root)
            if let Some((slot, variant)) = to_count.pop_front() {
                if slot >= self.root_slot() {
                    let own = self.own.entry(slot).or_default();
                    match variant {
                        Some(v) => own.0 = Some(v),
                        None => own.1 = true,
                    }
                    let mut events = vec![];
                    let w = self.count(slot, variant, true, &mut events);
                    self.out.push_str(&format!("+{w}\n"));
                    queue.extend(events);
                }
                continue;
            }
            // the pool service: blocks found safe to notarize in the middle of a window
            let mut events = vec![];
            self.waiting.extend(self.pending.drain(..));
            let finalized = self.highest_finalized();
            let (held, pool) = (&self.held, &self.pool);
            self.waiting.retain(|block| {
                if block.slot <= finalized {
                    return false;
                }
                let Some(parent) = held.get(block) else { return true };
                if pool.block_has_notar_fallback_or_stronger(*parent) {
                    events.push(VotorEvent::SafeToNotar(*block));
                    return false;
                }
                true
            });
            if events.is_empty() {
                break;
            }
            events.sort_by_key(|b| match b { VotorEvent::SafeToNotar(b) => (b.slot, b.block_id), _ => (0, Hash::default()) });
            queue.extend(events);
        }
    }

    /// The event of a step, as `Voter` takes it.
    fn line(&mut self, event: String) {
        self.out.push_str(&event);
        self.out.push('\n');
    }

    /// Ends a step: what Agave did in it, after the stake told again for each of its own votes
    /// (`+W ...` lines, between the event and this one).
    fn finish(&mut self) {
        self.out.push('=');
        let mut acts = std::mem::take(&mut self.acts);
        acts.sort();
        for a in acts {
            self.out.push(' ');
            self.out.push_str(&a);
        }
        self.out.push('\n');
    }
}

// --- scenarios ------------------------------------------------------------------------------

/// xorshift64*, as tests/vote_random.lean.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut s = self.0;
        s ^= s >> 12;
        s ^= s << 25;
        s ^= s >> 27;
        self.0 = s;
        s.wrapping_mul(0x2545F4914F6CDD1D) >> 11
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// What a slot comes to in the cluster, so that the certificates of a scenario could all exist
/// together (never a block final and its slot skipped, nor two blocks notarized in one slot).
#[derive(Clone, Copy)]
enum Outcome {
    /// a block notarized; final (slowly, at once, or not)
    Notarized(u64, u8),
    Skipped,
    /// a notar-fallback certificate for block 0, and one for block 1 too, and the slot skipped
    Split(bool),
}

fn certs_of(o: Outcome) -> Vec<(u8, u64)> {
    match o {
        Outcome::Notarized(v, f) => {
            let mut c = vec![(9, v), (10, v)];
            if f == 1 {
                c.push((7, 0));
            }
            if f == 2 {
                c.push((8, v));
            }
            c
        }
        Outcome::Skipped => vec![(11, 0)],
        Outcome::Split(both) => {
            let mut c = vec![(10, 0), (11, 0)];
            if both {
                c.push((10, 1));
            }
            c
        }
    }
}

/// The cluster's blocks: each block's parent (a block's id names its parent, so it is fixed once
/// chosen), and the blocks made final, all on one chain.
#[derive(Default)]
struct Tree {
    parent_of: HashMap<(Slot, u64), (Slot, u64)>,
    finals: Vec<(Slot, u64)>,
}

impl Tree {
    /// Is `a` an ancestor of `x` (or `x` itself), as far as parents are known?
    fn descends(&self, x: (Slot, u64), a: (Slot, u64)) -> bool {
        let mut cur = x;
        loop {
            if cur == a || a == (0, 0) {
                return true;
            }
            if cur.0 <= a.0 {
                return false;
            }
            match self.parent_of.get(&cur) {
                Some(&p) => cur = p,
                None => return false,
            }
        }
    }

    /// Makes `x` final if it can be: on the chain of every block final so far. A block whose parent is
    /// not chosen yet is given the highest final block before it.
    fn finalize(&mut self, x: (Slot, u64)) -> bool {
        if !self.parent_of.contains_key(&x) {
            let p = self.finals.iter().copied().filter(|f| f.0 < x.0).max().unwrap_or((0, 0));
            self.parent_of.insert(x, p);
        }
        let ok = self.finals.iter().all(|&f| {
            if f.0 < x.0 { self.descends(x, f) } else if f.0 > x.0 { self.descends(f, x) } else { f == x }
        });
        if ok && !self.finals.contains(&x) {
            self.finals.push(x);
        }
        ok
    }
}

fn random_scenario(world: &World, seed: u64, events: usize) -> String {
    let mut rng = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15).wrapping_add(1) | 1);
    let t0 = 1000;
    let mut node = Node::new(world, t0);
    node.out.push_str(&format!("S random {seed}\n"));
    node.start();
    let mut outcomes: HashMap<Slot, Outcome> = HashMap::new();
    let mut tree = Tree::default();
    let mut done = 0;
    let mut tries = 0;
    while done < events && tries < 20 * events {
        tries += 1;
        let frontier = 1 + (node.now - t0) / 400;
        let r = rng.below(100);
        if r < 22 {
            let now = node.now + 20 + rng.below(560);
            node.tick(now);
        } else if r < 42 {
            let slot = (frontier + rng.below(4)).saturating_sub(1).max(1);
            let variant = if rng.below(10) == 0 { 1 } else { 0 };
            // the parent: fixed once for each block (its id names it); else the block before, in a
            // window; at its start, or at times, another
            let parent = match tree.parent_of.get(&(slot, variant)) {
                Some(&p) => p,
                None => {
                    let held: Vec<Block> = {
                        let mut v: Vec<Block> = node.held.keys().copied().filter(|b| b.slot < slot).collect();
                        v.push(genesis());
                        v.sort();
                        v
                    };
                    let p = if slot % 4 != 0 && slot != 1 && rng.below(8) != 0 {
                        held.iter().rev().find(|b| b.slot == slot - 1).copied().unwrap_or(held[held.len() - 1])
                    } else if rng.below(10) < 7 {
                        held[held.len() - 1]
                    } else {
                        held[rng.below(held.len() as u64) as usize]
                    };
                    (p.slot, if p.slot == 0 { 0 } else { variant_of(&p.block_id) })
                }
            };
            if !node.block(slot, variant, parent.0, parent.1) {
                continue;
            }
            tree.parent_of.insert((slot, variant), parent);
        } else if r < 64 {
            let low = node.root_slot().max(frontier.saturating_sub(6)).max(1);
            let slot = low + rng.below(frontier + 2 - low);
            let o = *outcomes.entry(slot).or_insert_with(|| match rng.below(10) {
                0..=4 => Outcome::Notarized(0, rng.below(3) as u8),
                5 | 6 => Outcome::Skipped,
                7 => Outcome::Notarized(1, rng.below(3) as u8),
                8 => Outcome::Split(false),
                _ => Outcome::Split(true),
            });
            let certs = certs_of(o);
            let (kind, v) = certs[rng.below(certs.len() as u64) as usize];
            // a block final only on the chain of every other final block (as Theorem 1 has it)
            if kind == 7 || kind == 8 {
                let Outcome::Notarized(fv, _) = o else { unreachable!() };
                if !tree.finalize((slot, fv)) {
                    continue;
                }
            }
            node.certificate(kind, slot, v);
        } else if r < 97 {
            let low = node.root_slot().max(frontier.saturating_sub(4)).max(1);
            let slot = low + rng.below(frontier + 2 - low);
            let which = rng.below(20);
            let variant = if which < 10 { Some(0) } else if which < 13 { Some(1) } else { None };
            let add = 20 + rng.below(220);
            let before = node.out.len();
            node.votes(slot, variant, add);
            if node.out.len() == before {
                continue;
            }
        } else {
            node.standstill();
        }
        done += 1;
    }
    node.out
}

/// The hand-written scenarios: one script each, `name` then the steps.
const CASES: &[(&str, &str)] = &[
    // a window after another, every block final: notarize, finalize, root
    ("windows", "B 1 0 0 0; C 9 1 0; C 7 1 0; B 2 0 1 0; B 3 0 2 0; C 8 2 0; C 8 3 0; T 1500; \
                 B 4 0 3 0; C 9 3 0; B 5 0 4 0; B 6 0 5 0; B 7 0 6 0; C 8 7 0; T 3000"),
    // nothing comes: every slot of the first window skipped at its deadline, then the next window's
    ("timeouts", "T 1799; T 1800; T 2199; T 2200; T 2600; C 11 1 0; C 11 2 0; C 11 3 0; T 3000; T 3399; \
                  T 3400; T 5000"),
    // slot 1 opens the first window: notarized on genesis at once
    ("slot 1", "B 1 0 0 0; B 2 0 1 0; T 1700; B 3 0 2 0; T 2400"),
    // a block of slot 1 on something other than genesis is not voted for
    ("slot 1 parent", "B 2 0 0 0; B 1 0 0 0; B 3 0 2 0; T 2400"),
    // a later block of a window on a parent not voted for is not voted for; its slot is skipped
    ("not consecutive", "B 1 0 0 0; B 3 0 1 0; T 2300"),
    // a block final in a window nothing was ready in: its parent taken as ready (ByFinal)
    ("by final", "T 3000; B 1 0 0 0; B 2 0 1 0; B 3 0 2 0; B 4 0 3 0; B 5 0 4 0; C 8 5 0; T 3600; \
                  B 6 0 5 0; T 4000"),
    // the same, but the window was ready: nothing changes
    ("by final ready", "B 1 0 0 0; C 9 1 0; B 2 0 1 0; B 3 0 2 0; C 9 3 0; B 4 0 3 0; B 5 0 4 0; C 8 5 0; T 4000"),
    // a block final that is not held here: nothing to vote on, its slot is asked for
    ("final not held", "C 8 5 0; B 1 0 0 0; T 4000"),
    // notar-fallback in the first slot of a window: two fifths for another block
    ("fallback first", "B 1 0 0 0; V 1 1 250; V 1 1 160; T 2000"),
    // notar-fallback in the middle of a window: for a block held here but not voted for (its slot was
    // skipped), once its parent has a certificate; the stake comes first, then the block, then the certificate
    ("fallback middle", "B 1 0 0 0; T 2000; B 2 0 1 0; V 2 0 420; T 2100; C 10 1 0; T 2600"),
    ("fallback middle block last", "B 1 0 0 0; T 2000; V 2 0 420; C 9 1 0; T 2100; B 2 0 1 0; T 2600"),
    ("fallback middle parent not certified", "B 1 0 0 0; T 2000; B 2 0 1 0; V 2 0 420; T 2600; C 10 1 1; T 3000"),
    // a fifth for a block and three fifths for it or to skip
    ("fallback skip", "B 1 0 0 0; V 1 1 210; V 1 s 400; T 2000"),
    // skip-fallback: voted for a block, two fifths to skip or for others
    ("skip fallback", "B 1 0 0 0; V 1 s 300; V 1 1 160; T 2000"),
    ("skip fallback not", "B 1 0 0 0; V 1 s 250; V 1 1 160; T 2000"),
    ("skip fallback late", "B 1 0 0 0; V 1 0 300; V 1 s 390; T 1300; V 1 1 100; T 2000"),
    // no finalize vote where a fallback was cast
    ("fallback then notarized", "B 1 0 0 0; V 1 1 400; C 9 1 0; T 2000"),
    // the root's block (genesis) as a parent for a fallback vote in the middle of a window
    ("root parent", "B 1 0 0 0; B 2 1 0 0; V 2 0 420; T 1200; C 11 1 0; T 2600"),
    // standstill: deadlines grow by a twentieth a window after the last final slot
    ("stall", "B 1 0 0 0; C 9 1 0; C 7 1 0; X; T 1700; C 11 2 0; C 11 3 0; T 3300; T 3500; T 3800; \
               C 11 4 0; C 11 5 0; C 11 6 0; C 11 7 0; T 4000; T 5000; T 6000; T 7000"),
    ("stall long", "X; T 1800; C 11 1 0; C 11 2 0; C 11 3 0; T 2800; C 11 4 0; C 11 5 0; C 11 6 0; \
                    C 11 7 0; T 3900; C 11 8 0; C 11 9 0; C 11 10 0; C 11 11 0; T 5000; C 11 12 0; \
                    C 11 13 0; C 11 14 0; C 11 15 0; T 6000; C 11 16 0; C 11 17 0; C 11 18 0; C 11 19 0; \
                    T 7000; T 8000; T 9000"),
    // the wait while nothing is final: 400 ms times 1.05 for each window since, to the nanosecond
    // (three windows: 463.05 ms; ten: 651.56 ms), each tick a millisecond from it
    ("stall rounding", "X; C 11 1 0; C 11 2 0; C 11 3 0; C 11 4 0; C 11 5 0; C 11 6 0; C 11 7 0; \
                        C 11 8 0; C 11 9 0; C 11 10 0; C 11 11 0; T 1762; T 1763; T 1764; T 1800"),
    ("stall rounding far", "X; C 11 1 0; C 11 2 0; C 11 3 0; C 11 4 0; C 11 5 0; C 11 6 0; C 11 7 0; \
                        C 11 8 0; C 11 9 0; C 11 10 0; C 11 11 0; C 11 12 0; C 11 13 0; C 11 14 0; \
                        C 11 15 0; C 11 16 0; C 11 17 0; C 11 18 0; C 11 19 0; C 11 20 0; C 11 21 0; \
                        C 11 22 0; C 11 23 0; C 11 24 0; C 11 25 0; C 11 26 0; C 11 27 0; C 11 28 0; \
                        C 11 29 0; C 11 30 0; C 11 31 0; C 11 32 0; C 11 33 0; C 11 34 0; C 11 35 0; \
                        C 11 36 0; C 11 37 0; C 11 38 0; C 11 39 0; T 1946; T 1947; T 1948; T 1949; \
                        T 1950; T 1951; T 1952; T 2000"),
    // a standstill ends with a later final block
    ("stall ends", "X; B 1 0 0 0; C 8 1 0; T 1500; B 2 0 1 0; B 3 0 2 0; C 11 4 0; T 3000"),
    // certificates out of order: skip certificates make a later window ready
    ("skips ready", "C 11 3 0; C 11 2 0; B 1 0 0 0; C 9 1 0; B 4 0 1 0; T 1500; T 3000"),
    ("skip then notar", "C 11 1 0; C 11 2 0; C 11 3 0; B 4 0 0 0; T 1500"),
    // two notar-fallback certificates in one slot
    ("two fallbacks", "B 1 0 0 0; C 10 1 1; C 10 1 0; C 11 2 0; C 11 3 0; B 4 0 1 0; B 5 0 4 0; T 2500"),
    // a certificate for the root's slot
    ("root slot cert", "B 1 0 0 0; C 8 1 0; B 2 0 1 0; C 8 2 0; C 10 2 1; V 2 1 450; T 3000"),
];

fn case(world: &World, name: &str, script: &str) -> String {
    let mut node = Node::new(world, 1000);
    node.out.push_str(&format!("S {name}\n"));
    node.start();
    for step in script.split(';') {
        let w: Vec<&str> = step.split_whitespace().collect();
        let n = |i: usize| w[i].parse::<u64>().unwrap();
        match w[0] {
            "B" => assert!(node.block(n(1), n(2), n(3), n(4)), "{name}: block {step}"),
            "C" => node.certificate(n(1) as u8, n(2), n(3)),
            "V" => node.votes(n(1), if w[2] == "s" { None } else { Some(n(2)) }, n(3)),
            "T" => node.tick(n(1)),
            "X" => node.standstill(),
            _ => panic!("{name}: {step}"),
        }
    }
    node.out
}

const FIXTURE_SEEDS: u64 = 300;
const FIXTURE_EVENTS: usize = 60;

pub fn main() {
    let args: Vec<String> = std::env::args().collect();
    let dir = std::env::var("VOTOR_DIFF_DIR").unwrap_or_else(|_| "build/votor-diff/run".into());
    let world = World::new(Path::new(&dir));
    use std::io::Write;
    let mut stdout = std::io::stdout().lock();
    match args.get(1).map(String::as_str) {
        Some("cases") => {
            for (name, script) in CASES {
                stdout.write_all(case(&world, name, script).as_bytes()).unwrap();
            }
        }
        // what tests/votor/agave.txt holds: the hand-written scenarios and a few hundred random ones
        Some("fixture") => {
            for (name, script) in CASES {
                stdout.write_all(case(&world, name, script).as_bytes()).unwrap();
            }
            for seed in 1..=FIXTURE_SEEDS {
                stdout.write_all(random_scenario(&world, seed, FIXTURE_EVENTS).as_bytes()).unwrap();
            }
        }
        Some("random") => {
            let seed: u64 = args[2].parse().unwrap();
            let count: u64 = args[3].parse().unwrap();
            let events: usize = args[4].parse().unwrap();
            let counts = args.get(5).map(String::as_str) == Some("--counts");
            for k in 0..count {
                let trace = random_scenario(&world, seed + k, events);
                stdout.write_all(trace.as_bytes()).unwrap();
                if counts {
                    // Duplicate certificates can yield fewer steps than the event budget.
                    let steps = trace.lines().filter(|line| line.starts_with('=')).count();
                    writeln!(stdout, "end {steps}").unwrap();
                }
            }
        }
        _ => {
            eprintln!("usage: votor-diff cases | fixture | random SEED COUNT EVENTS [--counts]");
            std::process::exit(2);
        }
    }
}
