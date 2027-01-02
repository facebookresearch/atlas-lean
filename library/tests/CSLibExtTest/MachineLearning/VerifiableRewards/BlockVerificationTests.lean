/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.BlockVerification
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Tactic

/-!
# Tests for the verification of an answer by blocks

* `tries_law`, `mean_cost_instance`: one plus a number of failures with the geometric law of
  parameter `p ^ m` has the law of the number of tries of a block, so the first theorem applies;
  here every block has the same number of tries.
* `costs_half`: for `p = 1/2`, `c = 2` and `H = 12` steps, the mean costs with blocks of `1`, `2`,
  `3` and `12` steps are `72`, `96`, `160` and `57344 = (12 + 2) · 2 ^ 12`.
* For `p = 9/10` and `c = 1`: `1/10 ≤ log (10/9) ≤ 1/9` (`log_bounds`), so the best length lies
  between `2` and `3` (`bestLength_between`); the costs per step with blocks of `2`, `3` and `4`
  steps are `50/27`, `4000/2187` and `12500/6561` (`stepCost_values`), so `φ(3) < φ(2) < φ(4)`
  (`three_two_four`) and the cost per step is least at `3` among the integer lengths `m ≥ 1`
  (`three_is_best`).
-/

open Finset MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.VerifiableRewards.BlockVerification

namespace CSLibExtTest.MachineLearning.VerifiableRewards.BlockVerification

/-! ### The hypotheses on the tries hold -/

-- The success probability `p ^ m` of a try of a block, as an element of the unit interval.
noncomputable def tryProb (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (m : ℕ) : unitInterval :=
  ⟨p ^ m, (pow_pos hp0 m).le, pow_le_one₀ hp0.le hp1⟩

-- One plus a number of failures with the geometric law is a number of tries with its law.
theorem tries_law (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (m d : ℕ) :
    (geometricMeasure (tryProb p hp0 hp1 m)).real ((fun x : ℕ => x + 1) ⁻¹' {d}) =
      geometricTrialsPMF (p ^ m) d := by
  have hq : tryProb p hp0 hp1 m ≠ 0 := fun h => (pow_pos hp0 m).ne' (congrArg Subtype.val h)
  cases d with
  | zero =>
    have hset : (fun x : ℕ => x + 1) ⁻¹' {0} = ∅ := by
      ext x
      simp
    rw [hset, measureReal_empty]
    rfl
  | succ k =>
    have hset : (fun x : ℕ => x + 1) ⁻¹' {k + 1} = {k} := by
      ext x
      simp
    rw [hset, geometricMeasure_real_singleton hq]
    simp [geometricTrialsPMF, tryProb, mul_comm]

-- The theorem applies to these numbers of tries, here the same for all the blocks.
theorem mean_cost_instance (p c : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) {m : ℕ} (hm : 0 < m) (N : ℕ) :
    ∫ x, ((m : ℝ) + c) * ∑ _i ∈ range N, ((x + 1 : ℕ) : ℝ)
        ∂geometricMeasure (tryProb p hp0 hp1 m) = (m * N : ℕ) * stepCost p c m :=
  (mean_block_verification_cost (G := fun _ x => x + 1) (fun _ => by fun_prop) hp0 hp1 hm
    (fun _ d => tries_law p hp0 hp1 m d) N).2

/-! ### Exact costs -/

-- With `p = 1/2` and `c = 2`, for an answer of `H = 12` steps.
theorem costs_half :
    ((1 * 12 : ℕ) : ℝ) * stepCost (1 / 2) 2 (1 : ℕ) = 72 ∧
      ((2 * 6 : ℕ) : ℝ) * stepCost (1 / 2) 2 (2 : ℕ) = 96 ∧
      ((3 * 4 : ℕ) : ℝ) * stepCost (1 / 2) 2 (3 : ℕ) = 160 ∧
      ((12 * 1 : ℕ) : ℝ) * stepCost (1 / 2) 2 (12 : ℕ) = 57344 := by
  simp only [stepCost, Real.rpow_natCast]
  norm_num

/-! ### The best length for `p = 9/10` and `c = 1` -/

theorem log_bounds : 1 / 10 ≤ Real.log (9 / 10 : ℝ)⁻¹ ∧ Real.log (9 / 10 : ℝ)⁻¹ ≤ 1 / 9 := by
  have h1 := Real.one_sub_inv_le_log_of_pos (x := (9 / 10 : ℝ)⁻¹) (by norm_num)
  have h2 := Real.log_le_sub_one_of_pos (x := (9 / 10 : ℝ)⁻¹) (by norm_num)
  norm_num at h1 h2 ⊢
  exact ⟨h1, h2⟩

theorem bestLength_between : 2 < bestLength (9 / 10) 1 ∧ bestLength (9 / 10) 1 < 3 := by
  obtain ⟨hpos, hsq, -⟩ := best_block_length (p := 9 / 10) (c := 1) (by norm_num) (by norm_num)
    one_pos
  obtain ⟨hl, hu⟩ := log_bounds
  have hL : 0 < Real.log (9 / 10 : ℝ)⁻¹ := lt_of_lt_of_le (by norm_num) hl
  have h9 : 9 ≤ 1 / Real.log (9 / 10 : ℝ)⁻¹ := by
    rw [le_div_iff₀ hL]
    linarith
  have h10 : 1 / Real.log (9 / 10 : ℝ)⁻¹ ≤ 10 := by
    rw [div_le_iff₀ hL]
    linarith
  constructor <;> nlinarith

theorem stepCost_values :
    stepCost (9 / 10) 1 (2 : ℕ) = 50 / 27 ∧ stepCost (9 / 10) 1 (3 : ℕ) = 4000 / 2187 ∧
      stepCost (9 / 10) 1 (4 : ℕ) = 12500 / 6561 := by
  simp only [stepCost, Real.rpow_natCast]
  norm_num

-- Among the integer lengths `m ≥ 1`, the cost per step is least at `3`.
theorem three_is_best : ∀ m : ℕ, 1 ≤ m → stepCost (9 / 10) 1 (3 : ℕ) ≤ stepCost (9 / 10) 1 m := by
  obtain ⟨-, -, -, -, hbest, -⟩ := best_block_length (p := 9 / 10) (c := 1) (by norm_num)
    (by norm_num) one_pos
  obtain ⟨h2, h3⟩ := bestLength_between
  have hfl : ⌊bestLength (9 / 10) 1⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by linarith)]
    norm_num
    exact ⟨h2.le, h3⟩
  have hce : ⌈bestLength (9 / 10) 1⌉₊ = 3 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
    exact ⟨h2, h3.le⟩
  obtain ⟨v2, v3, -⟩ := stepCost_values
  intro m hm
  have h := hbest m hm
  rw [hfl, hce] at h
  simp only [show max 1 2 = 2 from rfl] at h
  rw [v2, v3] at h
  rw [v3]
  have : min (50 / 27 : ℝ) (4000 / 2187) = 4000 / 2187 := by norm_num
  rwa [this] at h

theorem three_two_four :
    stepCost (9 / 10) 1 (3 : ℕ) < stepCost (9 / 10) 1 (2 : ℕ) ∧
      stepCost (9 / 10) 1 (2 : ℕ) < stepCost (9 / 10) 1 (4 : ℕ) := by
  obtain ⟨v2, v3, v4⟩ := stepCost_values
  rw [v2, v3, v4]
  norm_num

end CSLibExtTest.MachineLearning.VerifiableRewards.BlockVerification
