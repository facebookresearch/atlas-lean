/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.MilinLogarithmicCoefficientsAMR22Problem6042
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import MathlibExt.Analysis.Complex.LogOnBall

/-! # Tests for `MathlibExt.Analysis.MilinLogarithmicCoefficientsAMR22Problem6042` -/

open MathlibExt.Analysis.Complex MathlibExt.Analysis.UnivalentClassSShared
  MathlibExt.Analysis.MilinLogarithmicCoefficientsAMR22Problem6042Wanted
open Finset Metric

namespace MathlibExtTest.MilinLogarithmicCoefficientsAMR22Problem6042

-- Every function in the class `S` has logarithmic coefficients.
example {f : ℂ → ℂ} (hf : IsNormalizedUnivalent f) : ∃ γ, IsLogCoeffs f γ := by
  obtain ⟨hd, hi, h0, h1⟩ := hf
  have hball : ball (0 : ℂ) 1 ∈ nhds 0 := ball_mem_nhds 0 one_pos
  have hs : ∀ z ≠ 0, dslope f 0 z = f z / z := fun z hz => by
    rw [dslope_of_ne _ hz, slope_def_field, h0, sub_zero, sub_zero]
  obtain ⟨L, hLd, hL0, hL⟩ := exists_log_of_ne_zero_on_ball 0 1 (dslope f 0)
    ((Complex.differentiableOn_dslope hball).mpr hd) (fun z hz => by
      rcases eq_or_ne z 0 with rfl | hz0
      · simp [h1]
      · rw [hs z hz0]
        exact div_ne_zero (fun h => hz0 (hi hz (by simp) (h.trans h0.symm))) hz0) 0
    (by simp [h1]) (by simp)
  refine ⟨fun k => iteratedDeriv k L 0 / k.factorial / 2, L, hLd, hL0,
    fun z hz hz0 => (hL z hz).trans (hs z hz0), fun z hz => ?_⟩
  have h := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_on_ball hLd hz)
  convert h using 1
  · ext k
    simp only [sub_zero, smul_eq_mul]
    ring
  · simp [hL0]

-- The value `γ 0` plays no role.
example (c : ℂ) : IsLogCoeffs (fun z => z) fun k => if k = 0 then c else 0 :=
  ⟨0, differentiableOn_const 0, rfl, fun z _ hz => by simp [hz], fun z _ => by simp⟩

/-- The Koebe function. -/
private noncomputable def koebe (z : ℂ) : ℂ := z / (1 - z) ^ 2

private theorem one_sub_ne_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 - z ≠ 0 := by
  rw [sub_ne_zero]
  rintro rfl
  simp at hz

private theorem koebe_mem : IsNormalizedUnivalent koebe := by
  refine ⟨?_, fun z hz w hw h => ?_, by simp [koebe], ?_⟩
  · exact differentiableOn_id.div (by fun_prop) fun z hz => pow_ne_zero 2 (one_sub_ne_zero hz)
  · have h1 : (z - w) * (1 - z * w) = 0 := by
      rw [koebe, koebe, div_eq_div_iff (pow_ne_zero 2 (one_sub_ne_zero hz))
        (pow_ne_zero 2 (one_sub_ne_zero hw))] at h
      linear_combination h
    refine sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (one_sub_ne_zero ?_))
    rw [mem_ball_zero_iff] at hz hw ⊢
    rw [norm_mul]
    nlinarith [norm_nonneg z, norm_nonneg w]
  · have h1 := (hasDerivAt_id' (0 : ℂ)).fun_div
      (((hasDerivAt_id' (0 : ℂ)).const_sub 1).fun_pow 2) (by simp)
    exact h1.deriv.trans (by simp)

private theorem koebe_isLogCoeffs : IsLogCoeffs koebe fun k => 1 / k := by
  refine ⟨fun z => 2 * -Complex.log (1 - z), ?_, by simp, fun z hz hz0 => ?_, fun z hz => ?_⟩
  · refine ((DifferentiableOn.clog (by fun_prop) fun z hz => ?_).fun_neg).const_mul _
    simpa [sub_eq_add_neg] using
      Complex.mem_slitPlane_of_norm_lt_one (z := -z) (by simpa using hz)
  · have := one_sub_ne_zero hz
    simp only [koebe, mul_neg, Complex.exp_neg, two_mul, Complex.exp_add, Complex.exp_log this]
    field_simp
  · have h := (Complex.hasSum_taylorSeries_neg_log' (mem_ball_zero_iff.mp hz)).mul_left 2
    refine h.congr_fun fun k => ?_
    push_cast
    ring

-- Milin's inequality is an equality for the Koebe function.
example (N : ℕ) : IsNormalizedUnivalent koebe ∧ IsLogCoeffs koebe (fun k => 1 / k) ∧
    ∑ n ∈ Icc 1 N, ∑ k ∈ Icc 1 n, (k : ℝ) * ‖(1 / k : ℂ)‖ ^ 2 =
      ∑ n ∈ Icc 1 N, ∑ k ∈ Icc 1 n, (1 : ℝ) / k := by
  refine ⟨koebe_mem, koebe_isLogCoeffs, sum_congr rfl fun n _ => sum_congr rfl fun k hk => ?_⟩
  have : (k : ℝ) ≠ 0 := by have := (mem_Icc.mp hk).1; positivity
  rw [norm_div, norm_one, Complex.norm_natCast]
  field_simp

-- For `N = 1` the inequality is `‖γ 1‖ ≤ 1`.
example {f : ℂ → ℂ} {γ : ℕ → ℂ} (hf : IsNormalizedUnivalent f) (hγ : IsLogCoeffs f γ) :
    ‖γ 1‖ ≤ 1 := by
  simpa [sq_le_one_iff₀] using milinConjecture_holds f γ hf hγ 1 le_rfl

end MathlibExtTest.MilinLogarithmicCoefficientsAMR22Problem6042
