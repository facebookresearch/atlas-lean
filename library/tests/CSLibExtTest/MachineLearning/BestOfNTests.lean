/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.BestOfN

/-!
# Tests for the best-of-n policy

Two responses `0 < 1`, the uniform reference distribution and the reward `r = (0, 1)`:

* the best of the draws `(0, 1)` is `1`;
* best-of-2 puts probability `1/4` on `0` and `3/4` on `1`, and so does the constant reward, whose
  ties are broken by the order `0 < 1`;
* its divergence from the reference is `(3/4) log 3 - log 2`, and the bound `log 2 - 1/2` holds;
* best-of-1 is the reference distribution, for every distribution and reward.
-/

namespace CSLibExtTest.MachineLearning.BestOfN

open Real Finset MeasureTheory InformationTheory Cslib.MachineLearning.BestOfN

private noncomputable def μ : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])

private def r : Fin 2 → ℝ := ![0, 1]

private theorem μ_apply (y : Fin 2) : (μ y).toReal = 1 / 2 := by
  simp [μ, PMF.ofFintype_apply]

/-! ### The best draw -/

example : best r ![(0 : Fin 2), 1] = 1 := by
  rw [best_eq_iff]
  refine ⟨fun i => ?_, 1, rfl⟩
  fin_cases i <;> simp [rank, r, Prod.Lex.toLex_le_toLex]

/-! ### Best-of-2 with the reward `(0, 1)` -/

private theorem cdfBelow_zero : cdfBelow μ r 0 = 0 := by
  rw [cdfBelow, sum_eq_zero]
  intro y hy
  simp only [mem_filter, mem_univ, true_and] at hy
  fin_cases y <;> norm_num [rank, r, Prod.Lex.toLex_lt_toLex] at hy

private theorem cdfBelow_one : cdfBelow μ r 1 = 1 / 2 := by
  have h : (univ.filter fun y : Fin 2 => rank r y < rank r 1) = {0} := by
    ext y
    fin_cases y <;> simp [rank, r, Prod.Lex.toLex_lt_toLex]
  rw [cdfBelow, h, sum_singleton, μ_apply]

private theorem bestOfN_zero : (bestOfN μ r 2 0).toReal = 1 / 4 := by
  rw [toReal_bestOfN, cdf_eq_cdfBelow_add, cdfBelow_zero, μ_apply]
  norm_num

private theorem bestOfN_one : (bestOfN μ r 2 1).toReal = 3 / 4 := by
  rw [toReal_bestOfN, cdf_eq_cdfBelow_add, cdfBelow_one, μ_apply]
  norm_num

example : (bestOfN μ r 2 0).toReal = 1 / 4 ∧ (bestOfN μ r 2 1).toReal = 3 / 4 :=
  ⟨bestOfN_zero, bestOfN_one⟩

-- With a constant reward the ties are broken by the order `0 < 1`: the same law.
example : (bestOfN μ (fun _ => 0) 2 1).toReal = 3 / 4 := by
  have h : (univ.filter fun y : Fin 2 => rank (fun _ => (0 : ℝ)) y < rank (fun _ => 0) 1) =
      {0} := by
    ext y
    fin_cases y <;> simp [rank, Prod.Lex.toLex_lt_toLex]
  rw [toReal_bestOfN, cdf_eq_cdfBelow_add, cdfBelow, h, sum_singleton, μ_apply, μ_apply]
  norm_num

/-! ### The divergence -/

example : (klDiv (bestOfN μ r 2).toMeasure μ.toMeasure).toReal = 3 / 4 * log 3 - log 2 := by
  rw [toReal_klDiv_toMeasure fun y hy => bestOfN_eq_zero μ r hy, Fin.sum_univ_two, bestOfN_zero,
    bestOfN_one, μ_apply, μ_apply]
  have h1 : (1 / 4 : ℝ) / (1 / 2) = 2⁻¹ := by norm_num
  have h2 : (3 / 4 : ℝ) / (1 / 2) = 3 / 2 := by norm_num
  rw [h1, h2, log_inv, log_div (by norm_num) (by norm_num)]
  ring

example : klDiv (bestOfN μ r 2).toMeasure μ.toMeasure ≤ ENNReal.ofReal (log 2 - 1 / 2) := by
  have h := klDiv_bestOfN_le μ r (n := 2)
  norm_num at h
  exact h

/-! ### Best-of-1 -/

example {Y : Type*} [Fintype Y] [LinearOrder Y] (ν : PMF Y) (r : Y → ℝ) (y : Y) :
    (bestOfN ν r 1 y).toReal = (ν y).toReal := by
  rw [toReal_bestOfN, pow_one, pow_one, cdf_eq_cdfBelow_add, add_sub_cancel_left]

end CSLibExtTest.MachineLearning.BestOfN
