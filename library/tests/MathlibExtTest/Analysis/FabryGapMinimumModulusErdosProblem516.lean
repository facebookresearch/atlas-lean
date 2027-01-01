/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FabryGapMinimumModulusErdosProblem516
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Tests for the minimum modulus of gap series

The gap series `∑ z ^ (k ^ 2) / (k ^ 2)!` satisfies all the hypotheses, so its minimum modulus is
unbounded. The exponential series, which has no gaps, does not satisfy the conclusion.
-/

open MathlibExt.Analysis.FabryGapMinimumModulusErdosProblem516Wanted Filter Nat

private theorem summable_squares {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    Summable fun k : ℕ => ((k ^ 2)! : 𝕜)⁻¹ * z ^ k ^ 2 := by
  have h := (NormedSpace.expSeries_div_summable z).comp_injective
    (Nat.pow_left_injective two_ne_zero)
  exact h.congr fun k => by simp [div_eq_inv_mul]

private theorem norm_tsum_squares_le (z : ℂ) :
    ‖∑' k : ℕ, ((k ^ 2)! : ℂ)⁻¹ * z ^ k ^ 2‖ ≤ Real.exp ‖z‖ := by
  have hterm (k : ℕ) : ‖((k ^ 2)! : ℂ)⁻¹ * z ^ k ^ 2‖ = ((k ^ 2)! : ℝ)⁻¹ * ‖z‖ ^ k ^ 2 := by
    simp
  refine (norm_tsum_le_tsum_norm (by simpa only [hterm] using summable_squares ‖z‖)).trans ?_
  simp only [hterm]
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have h := tsum_comp_le_tsum_of_inj (NormedSpace.expSeries_div_summable ‖z‖)
    (fun m => by positivity) (Nat.pow_left_injective two_ne_zero)
  exact le_of_eq_of_le (tsum_congr fun k => by simp [div_eq_inv_mul]) h

private theorem le_norm_tsum_squares {r : ℝ} (hr : 0 ≤ r) :
    r ≤ ‖∑' k : ℕ, ((k ^ 2)! : ℂ)⁻¹ * (r : ℂ) ^ k ^ 2‖ := by
  have h : ∑' k : ℕ, ((k ^ 2)! : ℂ)⁻¹ * (r : ℂ) ^ k ^ 2 =
      (∑' k : ℕ, ((k ^ 2)! : ℝ)⁻¹ * r ^ k ^ 2 : ℝ) := by
    push_cast
    rfl
  rw [h, Complex.norm_real]
  exact le_trans (by simpa using (summable_squares r).le_tsum 1 fun k _ => by positivity)
    (Real.le_norm_self _)

example (K : ℝ) : ∃ r : ℝ, 0 ≤ r ∧
    ∀ z : ℂ, ‖z‖ = r → K ≤ ‖∑' k : ℕ, ((k ^ 2)! : ℂ)⁻¹ * z ^ k ^ 2‖ := by
  obtain ⟨r, hr, h⟩ := fabryGapMinModulusLimsup_holds _ (fun k => ((k ^ 2)! : ℂ)⁻¹) (· ^ 2)
    (Nat.pow_left_strictMono two_ne_zero) (fun k => by simp [Nat.factorial_ne_zero])
    (tendsto_natCast_atTop_atTop.congr fun k => by push_cast; rw [pow_two, mul_self_div_self])
    (fun z => (summable_squares z).hasSum)
    ⟨1, 1, fun z => by simpa using norm_tsum_squares_le z⟩ (1 / 2) (by norm_num) (by norm_num)
    (max (K ^ 2) 0)
  have hr0 := le_of_max_le_right hr
  refine ⟨r, hr0, fun z hz => ?_⟩
  refine le_trans ?_ (h z r hz (by simp [abs_of_nonneg hr0]))
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le ((le_of_max_le_left hr).trans (le_norm_tsum_squares hr0))

example {r : ℝ} (hr : 0 < r) : ¬ ∀ z w : ℂ, ‖z‖ = r → ‖w‖ = r →
    ‖Complex.exp w‖ ^ (1 - 1 / 2 : ℝ) ≤ ‖Complex.exp z‖ := by
  intro h
  have := h (-r) r (by simp [abs_of_pos hr]) (by simp [abs_of_pos hr])
  rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_mul, Real.exp_le_exp] at this
  simp only [Complex.ofReal_re, Complex.neg_re] at this
  linarith
