/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PeerPrediction.CommonPrior
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Tests for common-prior signal models

* A symmetric worked example, not taken from the source: a fair prior on two states and
  likelihoods `1 / 4` and `3 / 4` of the high signal. The peer posterior of the high signal is
  `5 / 8`, that of the low signal is `3 / 8`.
* The same with likelihood `1 / 2` in both states: equal likelihood rows, so the signal is
  irrelevant.
* The numbers of the worked example of Miller, Resnick and Zeckhauser (Management Science 51(9),
  2005, p. 1361): likelihoods `0.85` and `0.45` of the high signal, here with a fair prior. The
  peer posteriors of the high signal are `37 / 52` and `15 / 28`.
-/
set_option autoImplicit false

@[expose] public section

open scoped BigOperators

namespace MathlibExtTest.GameTheory.PeerPrediction.CommonPrior

open MathlibExt.GameTheory.PeerPrediction
open MathlibExt.GameTheory.PeerPrediction.SignalModel

/-- The symmetric worked example (not from the source): fair prior; in state `ω` the signal
equals `ω` with probability `3 / 4`, so the high signal `1` has probability `1 / 4` in state `0`
and `3 / 4` in state `1`. -/
noncomputable def binary : SignalModel (Fin 2) (Fin 2) where
  prior _ := 1 / 2
  prior_pos _ := by norm_num
  prior_sum := by norm_num [Fin.sum_univ_two]
  lik ω s := if s = ω then 3 / 4 else 1 / 4
  lik_pos ω s := by split_ifs <;> norm_num
  lik_sum ω := by fin_cases ω <;> simp [Fin.sum_univ_two] <;> norm_num

/-- The irrelevant example: fair prior and likelihood `1 / 2` for each signal in each state. -/
noncomputable def irrelevant : SignalModel (Fin 2) (Fin 2) where
  prior _ := 1 / 2
  prior_pos _ := by norm_num
  prior_sum := by norm_num [Fin.sum_univ_two]
  lik _ _ := 1 / 2
  lik_pos _ _ := by norm_num
  lik_sum _ := by norm_num [Fin.sum_univ_two]

/-- Each signal of the symmetric example has marginal probability `1 / 2`. -/
theorem binary_signalProb (s : Fin 2) : binary.signalProb s = 1 / 2 := by
  fin_cases s <;> simp [signalProb, binary, Fin.sum_univ_two] <;> norm_num

/-- The joint law of two high signals is `5 / 16`. -/
theorem binary_pairLaw_one_one : binary.pairLaw 1 1 = 5 / 16 := by
  simp [pairLaw, binary, Fin.sum_univ_two]
  norm_num

/-- The joint law of a low and a high signal is `3 / 16`. -/
theorem binary_pairLaw_zero_one : binary.pairLaw 0 1 = 3 / 16 := by
  simp [pairLaw, binary, Fin.sum_univ_two]
  norm_num

/-- The peer posterior of the symmetric example: `5 / 8` on agreement and `3 / 8` otherwise. -/
theorem binary_peerPosterior (s s' : Fin 2) :
    binary.peerPosterior s s' = if s = s' then 5 / 8 else 3 / 8 := by
  fin_cases s <;> fin_cases s' <;>
    simp [peerPosterior, pairLaw, signalProb, binary, Fin.sum_univ_two] <;> norm_num

/-- `P(peer = 1 | own = 1) = 5 / 8`. -/
example : binary.peerPosterior 1 1 = 5 / 8 := by simp [binary_peerPosterior]

/-- `P(peer = 1 | own = 0) = 3 / 8`. -/
example : binary.peerPosterior 0 1 = 3 / 8 := by simp [binary_peerPosterior]

/-- The state posterior after the high signal puts `3 / 4` on the high state. -/
example : binary.statePosterior 1 1 = 3 / 4 := by
  rw [statePosterior, binary_signalProb]
  simp [binary]
  norm_num

/-- The mixture form of the peer posterior, instantiated: `3 / 4 * 3 / 4 + 1 / 4 * 1 / 4`. -/
example : binary.peerPosterior 1 1 =
    binary.statePosterior 1 0 * binary.lik 0 1 + binary.statePosterior 1 1 * binary.lik 1 1 := by
  rw [peerPosterior_eq_sum, Fin.sum_univ_two]

/-- Bayes' identity on the symmetric example: both sides are `3 / 16`. -/
example : binary.signalProb 0 * binary.peerPosterior 0 1 =
    binary.signalProb 1 * binary.peerPosterior 1 0 ∧
    binary.signalProb 0 * binary.peerPosterior 0 1 = 3 / 16 := by
  refine ⟨binary.signalProb_mul_peerPosterior_comm 0 1, ?_⟩
  simp [binary_signalProb, binary_peerPosterior]
  norm_num

/-- The peer posteriors are normalized: `5 / 8 + 3 / 8 = 1`. -/
example : binary.peerPosterior 1 0 + binary.peerPosterior 1 1 = 1 := by
  rw [← Fin.sum_univ_two (binary.peerPosterior 1), sum_peerPosterior]

/-- The symmetric example is stochastically relevant. -/
theorem binary_stochasticallyRelevant : binary.StochasticallyRelevant := by
  intro a b h
  have h1 := congrFun h 1
  simp only [binary_peerPosterior] at h1
  fin_cases a <;> fin_cases b <;> simp_all

/-- The law of the three-player signal profile `(1, 1, 0)`:
`1 / 2 * (1 / 4 * 1 / 4 * 3 / 4) + 1 / 2 * (3 / 4 * 3 / 4 * 1 / 4) = 3 / 32`. -/
example : binary.profileLaw ![(1 : Fin 2), 1, 0] = 3 / 32 := by
  simp [profileLaw, binary, Fin.sum_univ_two, Fin.prod_univ_three]
  norm_num

/-- The actual conditional law of player `2`'s signal given player `0`'s, in a population of
three, is the peer posterior. -/
example : (∑ θ ∈ (Finset.univ.filter (fun θ : Fin 3 → Fin 2 => θ 0 = 1)).filter
      (fun θ => θ 2 = 1), binary.profileLaw θ) /
    (∑ θ ∈ Finset.univ.filter (fun θ : Fin 3 → Fin 2 => θ 0 = 1), binary.profileLaw θ) =
    5 / 8 := by
  rw [condLaw_eq_peerPosterior binary (by decide : (0 : Fin 3) ≠ 2), binary_peerPosterior]
  simp

/-- The irrelevant example: the peer posterior is `1 / 2` whatever the signal. -/
theorem irrelevant_peerPosterior (s s' : Fin 2) : irrelevant.peerPosterior s s' = 1 / 2 := by
  simp [peerPosterior, pairLaw, signalProb, irrelevant]
  norm_num

/-- Likelihood `1 / 2` in both states removes stochastic relevance. -/
theorem irrelevant_not_stochasticallyRelevant : ¬ irrelevant.StochasticallyRelevant := by
  intro h
  have h01 : irrelevant.peerPosterior 0 = irrelevant.peerPosterior 1 := by
    funext s'
    rw [irrelevant_peerPosterior, irrelevant_peerPosterior]
  exact absurd (h h01) (by decide)

/-- The numbers of the source's worked example (p. 1361), with a fair prior: the high signal `1`
has probability `0.85` in the high state `1` and `0.45` in the low state `0`. -/
noncomputable def sourceExample : SignalModel (Fin 2) (Fin 2) where
  prior _ := 1 / 2
  prior_pos _ := by norm_num
  prior_sum := by norm_num [Fin.sum_univ_two]
  lik ω s := if ω = 1 then (if s = 1 then 17 / 20 else 3 / 20)
    else (if s = 1 then 9 / 20 else 11 / 20)
  lik_pos ω s := by split_ifs <;> norm_num
  lik_sum ω := by fin_cases ω <;> simp [Fin.sum_univ_two] <;> norm_num

/-- In the source's example, `P(peer = 1 | own = 1) = 37 / 52`. -/
theorem sourceExample_peerPosterior_one_one : sourceExample.peerPosterior 1 1 = 37 / 52 := by
  simp [peerPosterior, pairLaw, signalProb, sourceExample, Fin.sum_univ_two]
  norm_num

/-- In the source's example, `P(peer = 1 | own = 0) = 15 / 28`. -/
theorem sourceExample_peerPosterior_zero_one : sourceExample.peerPosterior 0 1 = 15 / 28 := by
  simp [peerPosterior, pairLaw, signalProb, sourceExample, Fin.sum_univ_two]
  norm_num

/-- The source's example is stochastically relevant: its two peer posteriors differ. -/
theorem sourceExample_stochasticallyRelevant : sourceExample.StochasticallyRelevant := by
  intro a b h
  have h1 := congrFun h 1
  revert h1
  fin_cases a <;> fin_cases b <;>
    norm_num [sourceExample_peerPosterior_zero_one, sourceExample_peerPosterior_one_one]

end MathlibExtTest.GameTheory.PeerPrediction.CommonPrior
