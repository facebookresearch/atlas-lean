/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Regret
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Common-prior signal models for peer prediction

The signal model of Miller, Resnick and Zeckhauser's peer-prediction method: a finite set of
latent states with a full-support common prior, and a finite signal set; conditional on the
state, the players' signals are independent and identically distributed, with positive
likelihoods. The law of a whole signal profile is the prior mixture of product likelihoods.

The model asks only for a positive prior and positive likelihood rows. Different states may have
equal likelihood rows, and stochastic relevance is not assumed: the source's setup distinguishes
the rows, and its Proposition 1 assumes stochastic relevance, which is here the separate
hypothesis `SignalModel.StochasticallyRelevant`.

From the model we derive, rather than assume, the signal marginal, the joint law of two players'
signals, the posterior on states and the posterior predictive law of another player's signal
(the peer posterior). The peer posterior is the actual conditional law, under the profile law,
of any other player's signal given one player's signal.

## Main definitions

* `PeerPrediction.SignalModel`: full-support prior and positive conditionally iid likelihoods.
* `SignalModel.signalProb`, `SignalModel.pairLaw`, `SignalModel.profileLaw`: signal marginal,
  two-signal joint law and signal-profile law, each a mixture over states.
* `SignalModel.statePosterior`, `SignalModel.peerPosterior`: Bayes posteriors.
* `SignalModel.StochasticallyRelevant`: distinct signals give distinct peer posteriors.

## Main results

* `SignalModel.signalProb_pos`, `SignalModel.sum_signalProb`: the marginal is a positive
  probability distribution.
* `SignalModel.isSimplex_statePosterior`, `SignalModel.isSimplex_peerPosterior`: both
  posteriors are normalized, and `SignalModel.peerPosterior_pos` gives full support.
* `SignalModel.peerPosterior_eq_sum`: the peer posterior is the state posterior mixed through
  the likelihoods.
* `SignalModel.pairLaw_comm`, `SignalModel.signalProb_mul_peerPosterior_comm`: symmetry of the
  joint law and Bayes' identity.
* `SignalModel.sum_profileLaw_filter`, `SignalModel.sum_profileLaw_filter_filter`,
  `SignalModel.condLaw_eq_peerPosterior`: marginals of the profile law, and the conditional law
  of a distinct player's signal.

## References

* N. Miller, P. Resnick and R. Zeckhauser, *Eliciting Informative Feedback: The Peer-Prediction
  Method*, Management Science 51(9) (2005), 1359–1373, Sections 2 and 2.1.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators

namespace MathlibExt.GameTheory.PeerPrediction

open MathlibExt.GameTheory.Regret (IsSimplex isSimplex_iff)

/-- **Common-prior signal model** (Miller, Resnick and Zeckhauser, Section 2). Finite latent
states `Ω` with a full-support prior and finite signals `S`; given the state `ω`, each player's
signal is drawn independently from the positive likelihood row `lik ω`. Rows of different states
may coincide; stochastic relevance is the separate predicate `StochasticallyRelevant`. -/
structure SignalModel (Ω S : Type*) [Fintype Ω] [Fintype S] where
  /-- The common prior on latent states. -/
  prior : Ω → ℝ
  /-- Every state has positive prior probability. -/
  prior_pos : ∀ ω, 0 < prior ω
  /-- The prior is a probability distribution. -/
  prior_sum : ∑ ω, prior ω = 1
  /-- `lik ω s` is the probability of signal `s` in state `ω`. -/
  lik : Ω → S → ℝ
  /-- Every likelihood is positive. -/
  lik_pos : ∀ ω s, 0 < lik ω s
  /-- Every likelihood row is a probability distribution. -/
  lik_sum : ∀ ω, ∑ s, lik ω s = 1

namespace SignalModel

variable {Ω S : Type*} [Fintype Ω] [Fintype S] (M : SignalModel Ω S)

/-- The marginal probability of a signal: `∑ ω, prior ω * lik ω s`. -/
noncomputable def signalProb (s : S) : ℝ :=
  ∑ ω, M.prior ω * M.lik ω s

/-- The joint probability that two distinct players observe the signals `s` and `s'`:
`∑ ω, prior ω * lik ω s * lik ω s'`. -/
noncomputable def pairLaw (s s' : S) : ℝ :=
  ∑ ω, M.prior ω * M.lik ω s * M.lik ω s'

/-- The law of a signal profile `θ` of the players `ι`: the prior mixture of the product of
their likelihoods, `∑ ω, prior ω * ∏ i, lik ω (θ i)`. -/
noncomputable def profileLaw {ι : Type*} [Fintype ι] (θ : ι → S) : ℝ :=
  ∑ ω, M.prior ω * ∏ i, M.lik ω (θ i)

/-- Bayes' posterior probability of state `ω` after observing signal `s`. -/
noncomputable def statePosterior (s : S) (ω : Ω) : ℝ :=
  M.prior ω * M.lik ω s / M.signalProb s

/-- The peer posterior: the conditional probability that another player observes `s'`,
given one's own signal `s`, namely `pairLaw s s' / signalProb s`. -/
noncomputable def peerPosterior (s s' : S) : ℝ :=
  M.pairLaw s s' / M.signalProb s

/-- **Stochastic relevance** (Miller, Resnick and Zeckhauser, Section 2.1): distinct signals
induce distinct peer posteriors. -/
def StochasticallyRelevant : Prop :=
  Function.Injective M.peerPosterior

include M in
/-- A signal model has a state. -/
theorem nonempty_state : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hs := M.prior_sum
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hs
  exact zero_ne_one hs

include M in
/-- A signal model has a signal. -/
theorem nonempty_signal : Nonempty S := by
  obtain ⟨ω⟩ := M.nonempty_state
  by_contra h
  rw [not_nonempty_iff] at h
  have hs := M.lik_sum ω
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hs
  exact zero_ne_one hs

/-- Every signal has positive marginal probability. -/
theorem signalProb_pos (s : S) : 0 < M.signalProb s := by
  have := M.nonempty_state
  exact Finset.sum_pos (fun ω _ => mul_pos (M.prior_pos ω) (M.lik_pos ω s))
    Finset.univ_nonempty

/-- The signal marginal is a probability distribution. -/
theorem sum_signalProb : ∑ s, M.signalProb s = 1 := by
  unfold signalProb
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, M.lik_sum, mul_one]
  exact M.prior_sum

/-- Every pair of signals has positive joint probability. -/
theorem pairLaw_pos (s s' : S) : 0 < M.pairLaw s s' := by
  have := M.nonempty_state
  exact Finset.sum_pos
    (fun ω _ => mul_pos (mul_pos (M.prior_pos ω) (M.lik_pos ω s)) (M.lik_pos ω s'))
    Finset.univ_nonempty

/-- The joint law of two signals is symmetric. -/
theorem pairLaw_comm (s s' : S) : M.pairLaw s s' = M.pairLaw s' s :=
  Finset.sum_congr rfl fun _ _ => by ring

/-- Summing the joint law over the other signal gives the marginal. -/
theorem sum_pairLaw (s : S) : ∑ s', M.pairLaw s s' = M.signalProb s := by
  unfold pairLaw signalProb
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, M.lik_sum, mul_one]

/-- The state posterior is positive. -/
theorem statePosterior_pos (s : S) (ω : Ω) : 0 < M.statePosterior s ω :=
  div_pos (mul_pos (M.prior_pos ω) (M.lik_pos ω s)) (M.signalProb_pos s)

/-- The state posterior sums to one. -/
theorem sum_statePosterior (s : S) : ∑ ω, M.statePosterior s ω = 1 := by
  unfold statePosterior
  rw [← Finset.sum_div]
  exact div_self (M.signalProb_pos s).ne'

/-- **Posterior normalization.** The state posterior is a probability distribution. -/
theorem isSimplex_statePosterior (s : S) : IsSimplex (M.statePosterior s) :=
  (isSimplex_iff _).mpr ⟨fun ω => (M.statePosterior_pos s ω).le, M.sum_statePosterior s⟩

/-- The peer posterior is positive. -/
theorem peerPosterior_pos (s s' : S) : 0 < M.peerPosterior s s' :=
  div_pos (M.pairLaw_pos s s') (M.signalProb_pos s)

/-- The peer posterior sums to one. -/
theorem sum_peerPosterior (s : S) : ∑ s', M.peerPosterior s s' = 1 := by
  unfold peerPosterior
  rw [← Finset.sum_div, M.sum_pairLaw]
  exact div_self (M.signalProb_pos s).ne'

/-- **Posterior normalization.** The peer posterior is a probability distribution. -/
theorem isSimplex_peerPosterior (s : S) : IsSimplex (M.peerPosterior s) :=
  (isSimplex_iff _).mpr ⟨fun s' => (M.peerPosterior_pos s s').le, M.sum_peerPosterior s⟩

/-- The peer posterior is the state posterior pushed through the likelihoods:
`peerPosterior s s' = ∑ ω, statePosterior s ω * lik ω s'`. -/
theorem peerPosterior_eq_sum (s s' : S) :
    M.peerPosterior s s' = ∑ ω, M.statePosterior s ω * M.lik ω s' := by
  unfold peerPosterior pairLaw
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  unfold statePosterior
  ring

/-- `signalProb s * peerPosterior s s'` is the joint law `pairLaw s s'`. -/
theorem signalProb_mul_peerPosterior (s s' : S) :
    M.signalProb s * M.peerPosterior s s' = M.pairLaw s s' := by
  unfold peerPosterior
  exact mul_div_cancel₀ _ (M.signalProb_pos s).ne'

/-- **Bayes' identity.**
`signalProb s * peerPosterior s s' = signalProb s' * peerPosterior s' s`. -/
theorem signalProb_mul_peerPosterior_comm (s s' : S) :
    M.signalProb s * M.peerPosterior s s' = M.signalProb s' * M.peerPosterior s' s := by
  rw [M.signalProb_mul_peerPosterior, M.signalProb_mul_peerPosterior, M.pairLaw_comm]

/-! ### The law of a signal profile -/

section Profile

variable {ι : Type*} [Fintype ι]

/-- The profile law is positive. -/
theorem profileLaw_pos (θ : ι → S) : 0 < M.profileLaw θ := by
  have := M.nonempty_state
  exact Finset.sum_pos
    (fun ω _ => mul_pos (M.prior_pos ω)
      (Finset.prod_pos fun i _ => M.lik_pos ω (θ i)))
    Finset.univ_nonempty

/-- A profile-law sum weighted by a product of per-player factors factorizes in each state. -/
private theorem sum_profileLaw_mul_prod [DecidableEq ι] (h : ι → S → ℝ) :
    ∑ θ : ι → S, M.profileLaw θ * ∏ k, h k (θ k) =
      ∑ ω, M.prior ω * ∏ k, ∑ x, M.lik ω x * h k x := by
  simp_rw [Fintype.prod_sum, profileLaw, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun θ _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

omit [Fintype S] in
/-- The product of one player's signal indicator. -/
private theorem prod_indicator [DecidableEq ι] [DecidableEq S] (θ : ι → S) (i : ι) (c : S) :
    ∏ k, (if k = i then (if θ k = c then (1 : ℝ) else 0) else 1) =
      if θ i = c then 1 else 0 :=
  (Finset.prod_ite_eq' Finset.univ i (fun k => if θ k = c then (1 : ℝ) else 0)).trans
    (by simp)

/-- A likelihood row against one signal's indicator. -/
private theorem sum_lik_indicator [DecidableEq S] (ω : Ω) (c : S) :
    ∑ x, M.lik ω x * (if x = c then (1 : ℝ) else 0) = M.lik ω c := by
  simp only [mul_ite, mul_one, mul_zero]
  simp

/-- The profile law is a probability distribution on signal profiles. -/
theorem sum_profileLaw [DecidableEq ι] : ∑ θ : ι → S, M.profileLaw θ = 1 := by
  have h := M.sum_profileLaw_mul_prod (ι := ι) (fun _ _ => 1)
  simp only [Finset.prod_const_one, mul_one, M.lik_sum] at h
  rw [h]
  exact M.prior_sum

/-- **Signal marginal of the profile law.** The probability that player `i` observes `c` is
`signalProb c`. -/
theorem sum_profileLaw_filter [DecidableEq ι] [DecidableEq S] (i : ι) (c : S) :
    ∑ θ ∈ Finset.univ.filter (fun θ : ι → S => θ i = c), M.profileLaw θ = M.signalProb c := by
  rw [Finset.sum_filter]
  have hθ : ∀ θ : ι → S, (if θ i = c then M.profileLaw θ else 0) =
      M.profileLaw θ * ∏ k, (if k = i then (if θ k = c then (1 : ℝ) else 0) else 1) := by
    intro θ
    rw [prod_indicator]
    split_ifs <;> simp
  simp_rw [hθ]
  rw [M.sum_profileLaw_mul_prod (fun k x => if k = i then (if x = c then (1 : ℝ) else 0) else 1)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hk : ∀ k, ∑ x, M.lik ω x * (if k = i then (if x = c then (1 : ℝ) else 0) else 1) =
      if k = i then M.lik ω c else 1 := by
    intro k
    by_cases hki : k = i
    · subst hki
      simp
    · simp [hki, M.lik_sum]
  simp_rw [hk]
  simp

/-- **Two-signal marginal of the profile law.** For distinct players `i ≠ j`, the probability
that `i` observes `c` and `j` observes `d` is `pairLaw c d`. -/
theorem sum_profileLaw_filter_filter [DecidableEq ι] [DecidableEq S] {i j : ι} (hij : i ≠ j)
    (c d : S) :
    ∑ θ ∈ (Finset.univ.filter (fun θ : ι → S => θ i = c)).filter (fun θ => θ j = d),
      M.profileLaw θ = M.pairLaw c d := by
  rw [Finset.sum_filter, Finset.sum_filter]
  set h : ι → S → ℝ := fun k x =>
    (if k = i then (if x = c then (1 : ℝ) else 0) else 1) *
      (if k = j then (if x = d then (1 : ℝ) else 0) else 1) with hh
  have hθ : ∀ θ : ι → S,
      (if θ i = c then (if θ j = d then M.profileLaw θ else 0) else 0) =
        M.profileLaw θ * ∏ k, h k (θ k) := by
    intro θ
    rw [hh]
    simp only
    rw [Finset.prod_mul_distrib, prod_indicator, prod_indicator]
    split_ifs <;> simp
  simp_rw [hθ]
  rw [M.sum_profileLaw_mul_prod h]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hk : ∀ k, ∑ x, M.lik ω x * h k x =
      (if k = i then M.lik ω c else 1) * (if k = j then M.lik ω d else 1) := by
    intro k
    rw [hh]
    by_cases hki : k = i
    · subst hki
      simp [hij]
    · by_cases hkj : k = j
      · subst hkj
        simp [hki]
      · simp [hki, hkj, M.lik_sum]
  simp_rw [hk]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- **The actual conditional law of a distinct player's signal.** Under the profile law, the
conditional probability that player `j ≠ i` observes `d`, given that player `i` observes `c`,
is the peer posterior `peerPosterior c d`. -/
theorem condLaw_eq_peerPosterior [DecidableEq ι] [DecidableEq S] {i j : ι} (hij : i ≠ j) (c d : S) :
    (∑ θ ∈ (Finset.univ.filter (fun θ : ι → S => θ i = c)).filter (fun θ => θ j = d),
        M.profileLaw θ) /
      (∑ θ ∈ Finset.univ.filter (fun θ : ι → S => θ i = c), M.profileLaw θ) =
      M.peerPosterior c d := by
  rw [M.sum_profileLaw_filter_filter hij, M.sum_profileLaw_filter]
  rfl

end Profile

end SignalModel

end MathlibExt.GameTheory.PeerPrediction
