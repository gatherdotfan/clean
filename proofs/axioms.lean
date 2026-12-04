import Proofs.Ask
import Proofs.VoterPaper
import Proofs.VoterModel
import Proofs.VoterEvents
import Proofs.VoterSafety
import Proofs.AlpenglowLive
import Proofs.AlpenglowProgress
import Proofs.VoteGuard
import Proofs.VoteService
import Proofs.AlpenglowGuard
import Proofs.VoterLive
import Proofs.VoterNetReady
import Proofs.VoterNetLive
import Proofs.VoterLiveFire
import Proofs.VoterLiveReady
import Proofs.AlpenglowTimed
import Proofs.VoterTimed
import Proofs.VoterLiveFinal
import Proofs.VoterArms
import Proofs.VotePool
import Proofs.VotePoolKeeps

/-! What each theorem the README names rests on. `make proofs` runs this after `lake build Proofs` and
requires every line to list only Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`): no unfinished proof (which shows as `sorryAx`), no axiom of this repository's, no proof
taken from the compiler's evaluation (which shows as `Lean.ofReduceBool`). -/

-- the voting rules
#print axioms Voter.parentReady_arms
#print axioms Voter.tick_live
#print axioms Voter.skipWindow_live
#print axioms Voter.keeps_run
#print axioms Voter.voted_by_deadline
-- the guard in front of what is sent
#print axioms VoteGuard.safe
#print axioms VoteGuard.fallback_limit
-- the vote service
#print axioms VoteService.rate_limit
#print axioms VoteService.outbox_bounded
#print axioms VoteService.rankFor_window
-- against the white paper
#print axioms Alpenglow.votes_run
#print axioms Alpenglow.final_notarized
#print axioms Alpenglow.guard_votes
-- refinement, and two questions asked of it
#print axioms Voter.votes_refine
#print axioms Voter.votes_refine_start
#print axioms Voter.Ask.one_per_slot
#print axioms Voter.Ask.final_alone
-- the votes `Voter` casts, in the paper's terms
#print axioms Voter.Paper.voter_votes
#print axioms Voter.Paper.voter_final_notarized
-- `Voter` runs the paper's Algorithms 1 and 2
#print axioms Voter.Model.voter_runs_model
#print axioms Voter.Events.voter_events
-- a network of correct nodes, and of nodes running `Voter`, is safe (Theorem 1)
#print axioms Alpenglow.Safety.Net.safety
#print axioms Voter.Safety.voter_safety
-- liveness in the model's terms, at one node (Lemmas 34 to 39)
#print axioms Alpenglow.first_ready_timeouts
#print axioms Alpenglow.timeouts_set
#print axioms Alpenglow.timeout_ready
#print axioms Alpenglow.timeout_votes
#print axioms Alpenglow.notarFallback_cast
#print axioms Alpenglow.skipFallback_cast
#print axioms Alpenglow.itsOver_notarized
-- `Voter`'s deadlines against the model's timeouts
#print axioms Voter.Events.voter_timing
#print axioms Voter.Events.deadline_exact
#print axioms Voter.Events.delay_ge
#print axioms Voter.Events.delay_calm
-- a network of correct nodes keeps going, without timing (Lemmas 36 to 42)
#print axioms Alpenglow.Safety.Live.skip_or_many
#print axioms Alpenglow.Safety.Live.stage_nf
#print axioms Alpenglow.Safety.Live.stage_cert
#print axioms Alpenglow.Safety.Live.stage_ready
#print axioms Alpenglow.Safety.Live.reach_spread
#print axioms Alpenglow.Safety.Live.keeps_going
#print axioms Alpenglow.Safety.Witness.hypotheses_hold
-- what `Voter` does on an endless run that keeps a network going (layer 2)
#print axioms Voter.Stream.timer_voted
#print axioms Voter.Stream.skip_fire
#print axioms Voter.Stream.notar_fire_first
#print axioms Voter.Stream.notar_fire_later
#print axioms Voter.Stream.start_covers
#print axioms Voter.Stream.ready_covers
#print axioms Voter.Stream.final_covers
#print axioms Voter.Stream.readyOf
-- the same rules in the liveness model's terms, for the `Live` read off the runs
#print axioms Voter.Stream.voter_start
#print axioms Voter.Stream.voter_ready
#print axioms Voter.Stream.voter_final
#print axioms Voter.Stream.voter_readyOf
#print axioms Voter.Stream.voter_tvote
#print axioms Voter.Stream.voter_sfire
#print axioms Voter.Stream.voter_nfire
-- so a network of `Voter`s keeps going, and the hypotheses hold together
#print axioms Voter.Stream.voter_lcorrect
#print axioms Voter.Stream.voter_keeps_going
#print axioms Voter.Stream.Witness.voter_hypotheses_hold
#print axioms Voter.Stream.Witness.voter_reaches
-- Theorem 2: a correct leader's blocks are finalized after GST, and the hypotheses hold together
#print axioms Alpenglow.Safety.TLive.theorem2
#print axioms Alpenglow.Safety.TLive.window_desc
-- some correct node finds a parent ready for the window, so Theorem 2 without that hypothesis
#print axioms Alpenglow.Safety.TLive.entered_of_vote
#print axioms Alpenglow.Safety.TLive.entered
#print axioms Alpenglow.Safety.TLive.theorem2_live
#print axioms Alpenglow.Safety.TWitness.lcorrect
#print axioms Alpenglow.Safety.TWitness.timed_hypotheses_hold
#print axioms Alpenglow.Safety.TWitness.timed_reaches
#print axioms Voter.Events.deadline_TO
-- which of Theorem 2's rules `Voter`'s code keeps
#print axioms Voter.Stream.voter_timed
#print axioms Voter.Stream.voter_arm
#print axioms Voter.Stream.voter_held
#print axioms Voter.Stream.voter_chain
#print axioms Voter.Stream.voter_enter
#print axioms Voter.Stream.voter_nf
#print axioms Voter.Stream.voter_tryFinal
#print axioms Voter.Stream.voter_skip
#print axioms Voter.Stream.voter_notar
#print axioms Voter.Stream.notI_tryWaiting
#print axioms Voter.Stream.Run.notI
#print axioms Voter.Stream.final_fire
#print axioms Voter.Stream.root_past
#print axioms Voter.Stream.voter_thonest
#print axioms Voter.Stream.voter_theorem2
#print axioms Voter.Stream.arms_apply
#print axioms Voter.Stream.timer_origin
#print axioms Voter.Stream.fires_of_time
#print axioms VoteService.weights_char
#print axioms VoteService.weights_skip
#print axioms VoteService.weights_notar
#print axioms VoteService.Keeps.pool_counts
#print axioms VoteService.Keeps.vote_keeps
#print axioms VoteService.Keeps.cleanHeard_below
#print axioms VoteService.Keeps.HI_vote
#print axioms VoteService.Keeps.inv_prune
#print axioms VoteService.Keeps.inv_certificate
#print axioms Voter.Stream.rep_true
