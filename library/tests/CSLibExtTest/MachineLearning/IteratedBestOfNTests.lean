/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.IteratedBestOfN
import Mathlib.Tactic

/-!
# Iterated best-of-n: tests

Two answers `0 < 1`, the law `μ = (3/4, 1/4)` and the reward `r = (0, 1)`:

* one round of best-of-2 gives `(9/16, 7/16)`;
* two rounds give `(81/256, 175/256)`, the law of best-of-4;
* the constant reward, whose ties are broken by the order `0 < 1`, gives the same law;
* after two rounds the answer `0` has probability `(3/4)^4 = 81/256`.
-/

namespace CSLibExtTest.MachineLearning.IteratedBestOfNTests

open Finset Cslib.MachineLearning.BestOfN Cslib.MachineLearning.IteratedBestOfN

private noncomputable def μ : PMF (Fin 2) :=
  PMF.ofFintype ![3 / 4, 1 / 4] (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ENNReal.div_add_div_same]
    norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num))

private theorem μ_apply (y : Fin 2) : (μ y).toReal = ![3 / 4, 1 / 4] y := by
  fin_cases y <;> simp [μ, PMF.ofFintype_apply, ENNReal.toReal_div]

private def r : Fin 2 → ℝ := ![0, 1]

-- The distribution functions of the rank under `μ`, for a reward that ranks `0` below `1`.
private theorem cdf_values (r' : Fin 2 → ℝ) (h : rank r' 0 < rank r' 1) :
    cdfBelow μ r' 0 = 0 ∧ cdf μ r' 0 = 3 / 4 ∧ cdfBelow μ r' 1 = 3 / 4 ∧ cdf μ r' 1 = 1 := by
  have h0 : (univ.filter fun y : Fin 2 => rank r' y < rank r' 0) = ∅ := by
    ext y
    fin_cases y <;> simp [h.not_gt]
  have h1 : (univ.filter fun y : Fin 2 => rank r' y < rank r' 1) = {0} := by
    ext y
    fin_cases y <;> simp [h]
  have hb0 : cdfBelow μ r' 0 = 0 := by rw [cdfBelow, h0, sum_empty]
  have hb1 : cdfBelow μ r' 1 = 3 / 4 := by
    rw [cdfBelow, h1, sum_singleton, μ_apply]
    simp
  refine ⟨hb0, ?_, hb1, ?_⟩
  · rw [cdf_eq_cdfBelow_add, hb0, μ_apply]
    simp
  · rw [cdf_eq_cdfBelow_add, hb1, μ_apply]
    norm_num

private theorem rank_r : rank r 0 < rank r 1 := by
  simp [rank, r, Prod.Lex.toLex_lt_toLex]

private theorem rank_const : rank (fun _ : Fin 2 ↦ (0 : ℝ)) 0 < rank (fun _ ↦ 0) 1 := by
  simp [rank, Prod.Lex.toLex_lt_toLex]

/-! ### One round -/

example : (bestOfN μ r 2 0).toReal = 9 / 16 ∧ (bestOfN μ r 2 1).toReal = 7 / 16 := by
  obtain ⟨h1, h2, h3, h4⟩ := cdf_values r rank_r
  rw [toReal_bestOfN, toReal_bestOfN, h1, h2, h3, h4]
  norm_num

/-! ### Two rounds are best-of-4 -/

example : ((fun ν ↦ bestOfN ν r 2)^[2] μ 0).toReal = 81 / 256 ∧
    ((fun ν ↦ bestOfN ν r 2)^[2] μ 1).toReal = 175 / 256 := by
  rw [(bestOfN_bestOfN μ r (n := 2) (k := 1)).2.2.1 2]
  obtain ⟨h1, h2, h3, h4⟩ := cdf_values r rank_r
  rw [toReal_bestOfN, toReal_bestOfN, h1, h2, h3, h4]
  norm_num

/-! ### Ties of reward are broken by the order -/

example : ((fun ν ↦ bestOfN ν (fun _ ↦ 0) 2)^[2] μ 1).toReal = 175 / 256 := by
  rw [(bestOfN_bestOfN μ (fun _ ↦ 0) (n := 2) (k := 1)).2.2.1 2]
  obtain ⟨-, -, h3, h4⟩ := cdf_values _ rank_const
  rw [toReal_bestOfN, h3, h4]
  norm_num

/-! ### The failure probability -/

example : 1 - ((fun ν ↦ bestOfN ν r 2)^[2] μ 1).toReal = (1 - 1 / 4) ^ (2 ^ 2) := by
  have h := (failure_iterate_bestOfN μ r (n := 2) (y := 1) (by simp [μ])
    (fun y' _ ↦ by fin_cases y' <;> simp [rank_r.le]) 2).1
  rw [h, μ_apply]
  simp

end CSLibExtTest.MachineLearning.IteratedBestOfNTests
