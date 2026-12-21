/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PeerPrediction.CommonPrior
public import MathlibExt.GameTheory.ProperScoring
public import MathlibExt.GameTheory.BayesianGame
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The peer-prediction method: truthful reporting is a strict Bayesian equilibrium

The mechanism of Miller, Resnick and Zeckhauser (Section 2.1): every player of a finite
population observes a signal of a common-prior signal model
(`MathlibExt.GameTheory.PeerPrediction.SignalModel`) and announces a signal. Each player `i` has
a fixed reference player `ρ.ref i ≠ i`, chosen independently of the reports. Player `i` is paid
the score, under a scoring rule `R`, of the peer posterior of `i`'s announcement, evaluated at
the reference player's announcement. Players are risk neutral and have no other utility.

The population is a Bayesian game (`MathlibExt.GameTheory.BayesianGame`) whose prior is the
signal-profile law. Its ex-interim payoff of an arbitrary strategy profile is computed from the
model (`SignalModel.condInterim_game`): it is the expected score of the announced posterior
against the reference player's actual strategy, under the actual conditional law of the
reference player's signal.

## Main results

* `SignalModel.condInterim_deviate_lt`, `SignalModel.isBayesNash_truthful`: Proposition 1 of the
  source. If `R` is strictly proper on full-support reports and the model is stochastically
  relevant, every false announcement is strictly worse than the truth at every type, against
  truthful others, and truthful reporting is a Bayesian Nash equilibrium.
* `SignalModel.isBayesNash_truthful_and_condInterim_lt_of_isStrictlyProper`,
  `SignalModel.isBayesNash_truthful_and_condInterim_lt_logRule`: the same for any strictly proper
  rule, and for the original real logarithmic rule.
* `SignalModel.forall_condInterim_deviate_lt_iff`: with such a rule, strict incentives at every
  type are equivalent to stochastic relevance.
* `SignalModel.condInterim_deviate_eq_of_peerPosterior_eq`: two signals with equal peer
  posteriors give tied payoffs.
* `SignalModel.isBayesNash_constant_iff`: when everybody announces the fixed signal `k`
  whatever they observe, the profile is a Bayesian Nash equilibrium exactly when no announcement
  scores more than `k` at the outcome `k`. Such equilibria carry no information.

## References

* N. Miller, P. Resnick and R. Zeckhauser, *Eliciting Informative Feedback: The Peer-Prediction
  Method*, Management Science 51(9) (2005), 1359–1373, Section 2.1 and Proposition 1.
* Y. Kong, K. Ligett and G. Schoenebeck, *Putting Peer Prediction Under the Micro(economic)scope
  and Making Truth-telling Focal*, WINE 2016, on uninformative equilibria.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators

namespace MathlibExt.GameTheory.PeerPrediction

open MathlibExt.GameTheory.Regret (IsSimplex isSimplex_iff)
open MathlibExt.GameTheory.ProperScoring (ScoringRule expectedScore IsStrictlyProper)

/-- **Admissible peer assignment.** Each player `i` is scored against a fixed reference player
`ref i`, different from `i`. -/
structure PeerAssignment (ι : Type*) where
  /-- The reference player of each player. -/
  ref : ι → ι
  /-- No player is their own reference. -/
  ref_ne : ∀ i, ref i ≠ i

/-- Strict propriety restricted to full-support reports: for probability distributions `p`
(the belief) and `q` (the report) with `q` positive everywhere and `q ≠ p`, reporting `q` scores
strictly less than reporting `p` in expectation under `p`. -/
def IsStrictlyProperOnPositive (X : Type*) [Fintype X] (R : ScoringRule X) : Prop :=
  ∀ p q, IsSimplex p → IsSimplex q → (∀ x, 0 < q x) → q ≠ p →
    expectedScore X R p q < expectedScore X R p p

/-- A strictly proper rule is strictly proper on full-support reports. -/
theorem IsStrictlyProperOnPositive.of_isStrictlyProper {X : Type*} [Fintype X]
    {R : ScoringRule X} (hR : IsStrictlyProper X R) : IsStrictlyProperOnPositive X R :=
  fun p q hp hq _ hne => lt_of_le_of_ne (hR.1 p q hp hq) (fun h => hne (hR.2 p q hp hq h))

/-- The real logarithmic rule `ProperScoring.logRule`, which is not strictly proper on the whole
simplex, is strictly proper on full-support reports. -/
theorem isStrictlyProperOnPositive_logRule (X : Type*) [Fintype X] :
    IsStrictlyProperOnPositive X (ProperScoring.logRule X) :=
  fun p q hp hq hpos hne => ProperScoring.logScore_lt_of_fullSupport X p q hp hq hne hpos

namespace SignalModel

variable {Ω S : Type*} [Fintype Ω] [Fintype S] (M : SignalModel Ω S)

/-- The payment to a player who announces `report` when the reference player announces
`peerReport`: the score `R (peerPosterior report) peerReport`. -/
noncomputable def payment (R : ScoringRule S) (report peerReport : S) : ℝ :=
  R (M.peerPosterior report) peerReport

/-- The interim payoff of announcing `report` at own signal `own` when the reference player
follows the strategy `peer`: the payment averaged over the peer posterior of the reference
player's signal. -/
noncomputable def interimPayoff (R : ScoringRule S) (own report : S) (peer : S → S) : ℝ :=
  ∑ s', M.peerPosterior own s' * M.payment R report (peer s')

/-- Against a truthful reference player, the interim payoff of announcing `report` is the
expected score of the report's peer posterior under the own peer posterior. -/
theorem interimPayoff_id (R : ScoringRule S) (own report : S) :
    M.interimPayoff R own report id =
      expectedScore S R (M.peerPosterior own) (M.peerPosterior report) :=
  rfl

/-- Against a reference player who always announces `k`, the interim payoff of announcing
`report` is `payment R report k`, whatever the own signal. -/
theorem interimPayoff_const (R : ScoringRule S) (own report k : S) :
    M.interimPayoff R own report (fun _ => k) = M.payment R report k := by
  unfold interimPayoff
  rw [← Finset.sum_mul, M.sum_peerPosterior, one_mul]

/-- Announcements with equal peer posteriors earn equal interim payoffs. -/
theorem interimPayoff_eq_of_peerPosterior_eq (R : ScoringRule S) {a b : S}
    (h : M.peerPosterior a = M.peerPosterior b) (own : S) (peer : S → S) :
    M.interimPayoff R own a peer = M.interimPayoff R own b peer := by
  simp only [interimPayoff, payment, h]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq S]

/-- **The peer-prediction game.** The players `ι` observe the signals of the model, with the
signal-profile law as common prior, and announce signals. Player `i` receives
`payment R (a i) (a (ρ.ref i))` at the announcement profile `a`, and nothing that depends on the
signals directly. -/
noncomputable def game (ρ : PeerAssignment ι) (R : ScoringRule S) :
    BayesianGame ι (fun _ => S) (fun _ => S) where
  prior := M.profileLaw
  prior_nonneg θ := (M.profileLaw_pos θ).le
  prior_sum := M.sum_profileLaw
  prior_pos i c := by
    rw [M.sum_profileLaw_filter i c]
    exact M.signalProb_pos c
  utility i _ a := M.payment R (a i) (a (ρ.ref i))
  action_nonempty _ := M.nonempty_signal

/-- Truthful reporting: every player announces the signal observed. -/
def truthful : ι → S → S := fun _ => id

/-- The uninformative profile in which every player announces `k`, whatever they observe. -/
def constant (k : S) : ι → S → S := fun _ _ => k

/-- **The ex-interim payoff of any strategy profile.** In the peer-prediction game, the
conditional expected utility of player `i` at signal `c` under the strategy profile `σ` is the
interim payoff of `i`'s announcement `σ i c` against the reference player's strategy. -/
theorem condInterim_game (ρ : PeerAssignment ι) (R : ScoringRule S) (σ : ι → S → S) (i : ι)
    (c : S) :
    (M.game ρ R).condInterim σ i c = M.interimPayoff R c (σ i c) (σ (ρ.ref i)) := by
  have hne : i ≠ ρ.ref i := (ρ.ref_ne i).symm
  have hnum : ∑ θ ∈ Finset.univ.filter (fun θ : ι → S => θ i = c),
      M.profileLaw θ * M.payment R (σ i (θ i)) (σ (ρ.ref i) (θ (ρ.ref i))) =
      ∑ d, M.pairLaw c d * M.payment R (σ i c) (σ (ρ.ref i) d) := by
    rw [← Finset.sum_fiberwise _ (fun θ : ι → S => θ (ρ.ref i))]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← M.sum_profileLaw_filter_filter hne c d, Finset.sum_mul]
    refine Finset.sum_congr rfl fun θ hθ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ
    rw [hθ.1, hθ.2]
  have hden : (M.game ρ R).marginal i c = M.signalProb c := M.sum_profileLaw_filter i c
  change (∑ θ ∈ Finset.univ.filter (fun θ : ι → S => θ i = c),
      M.profileLaw θ * M.payment R (σ i (θ i)) (σ (ρ.ref i) (θ (ρ.ref i)))) /
      (M.game ρ R).marginal i c = _
  rw [hnum, hden, interimPayoff, Finset.sum_div]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [peerPosterior]
  ring

/-- Under truthful reporting, the ex-interim payoff at signal `c` is the expected score of the
truthful peer posterior. -/
theorem condInterim_truthful (ρ : PeerAssignment ι) (R : ScoringRule S) (i : ι) (c : S) :
    (M.game ρ R).condInterim truthful i c =
      expectedScore S R (M.peerPosterior c) (M.peerPosterior c) :=
  M.condInterim_game ρ R truthful i c

/-- When player `i` follows the plan `d` and everybody else reports truthfully, the
ex-interim payoff at signal `c` is the expected score of the peer posterior of `d c`. -/
theorem condInterim_deviate (ρ : PeerAssignment ι) (R : ScoringRule S) (i : ι) (d : S → S)
    (c : S) :
    (M.game ρ R).condInterim (Function.update truthful i d) i c =
      expectedScore S R (M.peerPosterior c) (M.peerPosterior (d c)) := by
  rw [M.condInterim_game ρ R, Function.update_self,
    Function.update_of_ne (ρ.ref_ne i)]
  rfl

/-- **Proposition 1 of Miller, Resnick and Zeckhauser, strict interim form.** If `R` is
strictly proper on full-support reports and the model is stochastically relevant, then for
every player `i`, every signal `c` and every plan `d` of `i` with `d c ≠ c`, deviating to `d`
from truthful reporting is strictly worse at signal `c`. -/
theorem condInterim_deviate_lt (ρ : PeerAssignment ι) {R : ScoringRule S}
    (hR : IsStrictlyProperOnPositive S R) (hrel : M.StochasticallyRelevant) (i : ι) (c : S)
    (d : S → S) (hd : d c ≠ c) :
    (M.game ρ R).condInterim (Function.update truthful i d) i c <
      (M.game ρ R).condInterim truthful i c := by
  rw [M.condInterim_deviate ρ R, M.condInterim_truthful ρ R]
  exact hR _ _ (M.isSimplex_peerPosterior c) (M.isSimplex_peerPosterior (d c))
    (M.peerPosterior_pos (d c)) (fun h => hd (hrel h))

/-- **Proposition 1 of Miller, Resnick and Zeckhauser, equilibrium form.** If `R` is strictly
proper on full-support reports and the model is stochastically relevant, truthful reporting is
a Bayesian Nash equilibrium of the peer-prediction game. -/
theorem isBayesNash_truthful (ρ : PeerAssignment ι) {R : ScoringRule S}
    (hR : IsStrictlyProperOnPositive S R) (hrel : M.StochasticallyRelevant) :
    (M.game ρ R).IsBayesNash truthful := by
  rw [BayesianGame.isBayesNash_iff]
  intro i c a
  by_cases ha : a = c
  · subst ha
    rw [M.condInterim_deviate ρ R, M.condInterim_truthful ρ R]
  · exact (M.condInterim_deviate_lt ρ hR hrel i c (fun _ => a) ha).le

/-- **Proposition 1 for strictly proper rules.** For a strictly proper scoring rule and a
stochastically relevant model, truthful reporting is a Bayesian Nash equilibrium, and every
false announcement at every signal is strictly worse than the truth. -/
theorem isBayesNash_truthful_and_condInterim_lt_of_isStrictlyProper (ρ : PeerAssignment ι)
    {R : ScoringRule S} (hR : IsStrictlyProper S R) (hrel : M.StochasticallyRelevant) :
    (M.game ρ R).IsBayesNash truthful ∧
      ∀ (i : ι) (c a : S), a ≠ c →
        (M.game ρ R).condInterim (Function.update truthful i (fun _ => a)) i c <
          (M.game ρ R).condInterim truthful i c :=
  ⟨M.isBayesNash_truthful ρ (.of_isStrictlyProper hR) hrel,
    fun i c _ ha => M.condInterim_deviate_lt ρ (.of_isStrictlyProper hR) hrel i c _ ha⟩

/-- **Proposition 1 for the logarithmic rule.** With the real logarithmic rule, which the
positive likelihoods keep away from zero reports, truthful reporting is a Bayesian Nash
equilibrium of a stochastically relevant model, and every false announcement is strictly
worse. -/
theorem isBayesNash_truthful_and_condInterim_lt_logRule (ρ : PeerAssignment ι)
    (hrel : M.StochasticallyRelevant) :
    (M.game ρ (ProperScoring.logRule S)).IsBayesNash truthful ∧
      ∀ (i : ι) (c a : S), a ≠ c →
        (M.game ρ (ProperScoring.logRule S)).condInterim
            (Function.update truthful i (fun _ => a)) i c <
          (M.game ρ (ProperScoring.logRule S)).condInterim truthful i c :=
  ⟨M.isBayesNash_truthful ρ (isStrictlyProperOnPositive_logRule S) hrel,
    fun i c _ ha => M.condInterim_deviate_lt ρ (isStrictlyProperOnPositive_logRule S) hrel i c _ ha⟩

/-- **Signals with equal peer posteriors tie.** If `a` and `c` have the same peer posterior,
announcing `a` at signal `c` against truthful others earns exactly the truthful payoff. -/
theorem condInterim_deviate_eq_of_peerPosterior_eq (ρ : PeerAssignment ι) (R : ScoringRule S)
    (i : ι) {a c : S} (h : M.peerPosterior a = M.peerPosterior c) :
    (M.game ρ R).condInterim (Function.update truthful i (fun _ => a)) i c =
      (M.game ρ R).condInterim truthful i c := by
  rw [M.condInterim_deviate ρ R, M.condInterim_truthful ρ R]
  exact congrArg (expectedScore S R (M.peerPosterior c)) h

/-- **Strict incentives are equivalent to stochastic relevance.** For a nonempty population
and a rule strictly proper on full-support reports, every false announcement is strictly worse
than the truth at every signal, against truthful others, exactly when the model is
stochastically relevant. -/
theorem forall_condInterim_deviate_lt_iff [Nonempty ι] (ρ : PeerAssignment ι)
    {R : ScoringRule S} (hR : IsStrictlyProperOnPositive S R) :
    (∀ (i : ι) (c a : S), a ≠ c →
        (M.game ρ R).condInterim (Function.update truthful i (fun _ => a)) i c <
          (M.game ρ R).condInterim truthful i c) ↔
      M.StochasticallyRelevant := by
  refine ⟨fun h a c hac => ?_, fun hrel i c a ha => M.condInterim_deviate_lt ρ hR hrel i c _ ha⟩
  by_contra hne
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hlt := h i c a hne
  rw [M.condInterim_deviate_eq_of_peerPosterior_eq ρ R i hac] at hlt
  exact lt_irrefl _ hlt

/-- When everybody announces `k`, a deviation of player `i` to the announcement `a` earns
`payment R a k` at every signal. -/
theorem condInterim_constant_deviate (ρ : PeerAssignment ι) (R : ScoringRule S) (k : S) (i : ι)
    (a c : S) :
    (M.game ρ R).condInterim (Function.update (constant k) i (fun _ => a)) i c =
      M.payment R a k := by
  rw [M.condInterim_game ρ R, Function.update_self, Function.update_of_ne (ρ.ref_ne i)]
  exact M.interimPayoff_const R c a k

/-- When everybody announces `k`, the ex-interim payoff at every signal is `payment R k k`. -/
theorem condInterim_constant (ρ : PeerAssignment ι) (R : ScoringRule S) (k : S) (i : ι)
    (c : S) :
    (M.game ρ R).condInterim (constant k) i c = M.payment R k k :=
  (M.condInterim_game ρ R (constant k) i c).trans (M.interimPayoff_const R c k k)

/-- **Uninformative equilibria.** For a nonempty population, the profile in which everybody
announces `k`, whatever they observe, is a Bayesian Nash equilibrium exactly when no
announcement `a` earns more than `k` does against the announcement `k`. -/
theorem isBayesNash_constant_iff [Nonempty ι] (ρ : PeerAssignment ι) (R : ScoringRule S)
    (k : S) :
    (M.game ρ R).IsBayesNash (constant k) ↔ ∀ a, M.payment R a k ≤ M.payment R k k := by
  rw [BayesianGame.isBayesNash_iff]
  constructor
  · intro h a
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hle := h i k a
    rwa [M.condInterim_constant_deviate ρ R, M.condInterim_constant ρ R] at hle
  · intro h i c a
    rw [M.condInterim_constant_deviate ρ R, M.condInterim_constant ρ R]
    exact h a

end SignalModel

end MathlibExt.GameTheory.PeerPrediction
