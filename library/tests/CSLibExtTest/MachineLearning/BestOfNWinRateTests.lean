/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.BestOfNWinRate

/-!
# Tests for the win rate of the best-of-n policy

* Best-of-1, for every distribution and reward: an independent reference draw is ranked below the
  policy's draw with probability less than `1/2`, and at most it with probability more than `1/2`.
* Two responses `0 < 1` with a constant reward, so that every pair of responses ties in reward,
  and the uniform reference distribution. Best-of-2 puts `1/4` on `0` and `3/4` on `1` (ties are
  broken by the order `0 < 1`). The reference draw is ranked below the policy's draw with
  probability `3/8` and at most it with probability `7/8`, on either side of `2/3`; in reward it
  is never strictly below and always at most.
-/

namespace CSLibExtTest.MachineLearning.BestOfNWinRate

open Finset Cslib.MachineLearning.BestOfN

/-! ### Best-of-1 -/

example {Y : Type*} [Fintype Y] [LinearOrder Y] (ν : PMF Y) (r : Y → ℝ) :
    ∑ y, ∑ y' with rank r y' < rank r y, (bestOfN ν r 1 y).toReal * (ν y').toReal < 1 / 2 ∧
      1 / 2 < ∑ y, ∑ y' with rank r y' ≤ rank r y, (bestOfN ν r 1 y).toReal * (ν y').toReal := by
  have h := winProb_bestOfN_lt ν r (n := 1)
  norm_num at h
  exact h

/-! ### Two responses with tied rewards -/

private noncomputable def μ : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])

private def c : Fin 2 → ℝ := fun _ => 0

private theorem μ_apply (y : Fin 2) : (μ y).toReal = 1 / 2 := by
  simp [μ, PMF.ofFintype_apply]

private theorem below_zero : (univ.filter fun y : Fin 2 => rank c y < rank c 0) = ∅ := by
  ext y
  fin_cases y <;> simp [rank, c, Prod.Lex.toLex_lt_toLex]

private theorem below_one : (univ.filter fun y : Fin 2 => rank c y < rank c 1) = {0} := by
  ext y
  fin_cases y <;> simp [rank, c, Prod.Lex.toLex_lt_toLex]

private theorem atMost_zero : (univ.filter fun y : Fin 2 => rank c y ≤ rank c 0) = {0} := by
  ext y
  fin_cases y <;> simp [rank, c, Prod.Lex.toLex_le_toLex]

private theorem atMost_one : (univ.filter fun y : Fin 2 => rank c y ≤ rank c 1) = univ := by
  ext y
  fin_cases y <;> simp [rank, c, Prod.Lex.toLex_le_toLex]

private theorem bestOfN_zero : (bestOfN μ c 2 0).toReal = 1 / 4 := by
  rw [toReal_bestOfN, cdf_eq_cdfBelow_add, cdfBelow, below_zero, sum_empty, μ_apply]
  norm_num

private theorem bestOfN_one : (bestOfN μ c 2 1).toReal = 3 / 4 := by
  rw [toReal_bestOfN, cdf_eq_cdfBelow_add, cdfBelow, below_one, sum_singleton, μ_apply, μ_apply]
  norm_num

-- The reference draw is ranked below the best-of-2 draw with probability `3/4 · 1/2 = 3/8`.
private theorem winProb_eq :
    ∑ y, ∑ y' with rank c y' < rank c y, (bestOfN μ c 2 y).toReal * (μ y').toReal = 3 / 8 := by
  rw [Fin.sum_univ_two, below_zero, below_one, sum_empty, sum_singleton, bestOfN_one, μ_apply]
  norm_num

-- It is ranked at most the best-of-2 draw with probability `1/4 · 1/2 + 3/4 = 7/8`.
private theorem winOrTieProb_eq :
    ∑ y, ∑ y' with rank c y' ≤ rank c y, (bestOfN μ c 2 y).toReal * (μ y').toReal = 7 / 8 := by
  rw [Fin.sum_univ_two, atMost_zero, atMost_one, sum_singleton, Fin.sum_univ_two, bestOfN_zero,
    bestOfN_one, μ_apply, μ_apply]
  norm_num

example : (3 / 8 : ℝ) < 2 / (2 + 1) ∧ (2 : ℝ) / (2 + 1) < 7 / 8 := by
  have h := winProb_bestOfN_lt μ c (n := 2)
  rw [winProb_eq, winOrTieProb_eq] at h
  exact_mod_cast h

-- In reward, the reference draw is never strictly below the best-of-2 draw, and always at most it.
example :
    ∑ y, ∑ y' with c y' < c y, (bestOfN μ c 2 y).toReal * (μ y').toReal = 0 ∧
      ∑ y, ∑ y' with c y' ≤ c y, (bestOfN μ c 2 y).toReal * (μ y').toReal = 1 := by
  have h0 : ∀ y : Fin 2, (univ.filter fun y' : Fin 2 => c y' < c y) = ∅ := fun y => by
    ext y'
    simp [c]
  have h1 : ∀ y : Fin 2, (univ.filter fun y' : Fin 2 => c y' ≤ c y) = univ := fun y => by
    ext y'
    simp [c]
  simp only [h0, h1, sum_empty, sum_const_zero, true_and]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, bestOfN_zero, bestOfN_one, μ_apply,
    μ_apply]
  norm_num

end CSLibExtTest.MachineLearning.BestOfNWinRate
