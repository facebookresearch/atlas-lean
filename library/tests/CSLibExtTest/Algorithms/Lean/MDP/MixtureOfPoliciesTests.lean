/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.MixtureOfPolicies
import Mathlib.Tactic.NormNum

/-!
# Mixing policies per episode or per step: tests

* Episodes of one step: for rewards in `[0, 1]`, averaging per step costs nothing.
* Episodes of two and three steps for the two policies that always take one action, with all the
  numbers, and the bound attained for two steps.
* Weights `1` and `0`: the average per step is the first policy, and the mixture per episode has its
  value.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.MixtureOfPoliciesTests

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.HistoryPolicy
  Cslib.Algorithms.Lean.MarkovDecision.MixtureOfPolicies MathlibExt.Probability.MarkovMixing

/-! ### Episodes of one step -/

-- With one step, the average per step has the mean value, for every reward in `[0, 1]`.
example {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] {available : S → Set A}
    (M : MDP S A ℝ) (hM : M.Stochastic) (s₀ : S) (w : PMF (Fin 2))
    (π : Fin 2 → HistoryPolicy available) (R : History S A 1 → ℝ)
    (hR : ∀ h, 0 ≤ R h ∧ R h ≤ 1) :
    episodeValue M hM s₀ (perStep w π) 1 R =
      ∑ i, (w i).toReal * episodeValue M hM s₀ (π i) 1 R := by
  have h := episodeValue_perStep_close M hM s₀ w π (δ := 1) (fun t h => by
    rw [tvDist]
    have h0 := fun i : Fin 2 => MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one
      ((π i).actionLaw t h)
    have : ∑ a, |((π 0).actionLaw t h a).toReal - ((π 1).actionLaw t h a).toReal| ≤ 2 := by
      calc _ ≤ ∑ a, (((π 0).actionLaw t h a).toReal + ((π 1).actionLaw t h a).toReal) :=
            Finset.sum_le_sum fun a _ => (abs_sub _ _).trans (by
              rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg])
        _ = 2 := by rw [Finset.sum_add_distrib, h0, h0]; norm_num
    linarith) 1 R hR
  norm_num at h
  rw [Fin.sum_univ_two]
  linarith

/-! ### Two and three steps -/

-- Two steps: the average per step has `1/2` where both policies have `1`, and `1/2` where both
-- have `0`.
example : episodeValue twoActions twoActions_stochastic ()
      (perStep (PMF.uniformFintype (Fin 2)) always) 2 (sameReward 2) = 1 / 2 ∧
    episodeValue twoActions twoActions_stochastic ()
      (perStep (PMF.uniformFintype (Fin 2)) always) 2 (fun h => 1 - sameReward 2 h) = 1 / 2 := by
  obtain ⟨-, -, -, h1, -, -, h2⟩ := episodeValue_sameReward (H := 2) (by norm_num)
  rw [h1, h2]
  norm_num

-- Three steps: `1/4` and `3/4`.
example : episodeValue twoActions twoActions_stochastic ()
      (perStep (PMF.uniformFintype (Fin 2)) always) 3 (sameReward 3) = 1 / 4 ∧
    episodeValue twoActions twoActions_stochastic ()
      (perStep (PMF.uniformFintype (Fin 2)) always) 3 (fun h => 1 - sameReward 3 h) = 3 / 4 := by
  obtain ⟨-, -, -, h1, -, -, h2⟩ := episodeValue_sameReward (H := 3) (by norm_num)
  rw [h1, h2]
  norm_num

-- The bound is attained for two steps: the gap `1/2` equals `(1/2) (1/2) 2 (2 - 1) 1^2`.
example : |episodeValue twoActions twoActions_stochastic ()
      (perStep (PMF.uniformFintype (Fin 2)) always) 2 (sameReward 2) -
        ∑ i, ((PMF.uniformFintype (Fin 2)) i).toReal *
          episodeValue twoActions twoActions_stochastic () (always i) 2 (sameReward 2)| =
      ((PMF.uniformFintype (Fin 2)) 0).toReal * ((PMF.uniformFintype (Fin 2)) 1).toReal *
        (2 : ℕ) * ((2 : ℕ) - 1) * 1 ^ 2 := by
  obtain ⟨-, h0, -, h1, -, -, -⟩ := episodeValue_sameReward (H := 2) (by norm_num)
  rw [h1, Fin.sum_univ_two, h0, h0]
  simp [PMF.uniformFintype_apply]
  norm_num

/-! ### Weights `1` and `0` -/

-- With all the weight on the first policy, the average per step is that policy.
example {S A : Type} {available : S → Set A} (π : Fin 2 → HistoryPolicy available) (t : ℕ)
    (h : History S A t) : (perStep (PMF.pure 0) π).actionLaw t h = (π 0).actionLaw t h :=
  PMF.pure_bind _ _

-- With all the weight on the first policy, the mixture per episode has the value of that policy.
example {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] {available : S → Set A}
    (M : MDP S A ℝ) (hM : M.Stochastic) (s₀ : S) (π : Fin 2 → HistoryPolicy available) (H : ℕ)
    (R : History S A H → ℝ) :
    episodeValue M hM s₀ (perEpisode (PMF.pure 0) π) H R = episodeValue M hM s₀ (π 0) H R := by
  rw [(law_perEpisode M hM s₀ (PMF.pure 0) π).2.1 H R, Fin.sum_univ_two]
  simp

end CSLibExtTest.Algorithms.Lean.MDP.MixtureOfPoliciesTests
