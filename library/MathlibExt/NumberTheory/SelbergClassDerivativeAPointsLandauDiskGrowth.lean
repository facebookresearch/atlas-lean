/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauRegularity
import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauStrip
import Mathlib.Analysis.Complex.Liouville

/-!
# Derivative growth on moving disks

The radius may grow proportionally to the height. Keeping its linear dependence in the
exponent allows the log-derivative estimate to remain uniform as the contour moves left.
-/

open Complex Filter Metric

namespace MetaMathlibExt.SelbergClassFunction

private lemma norm_le_in_disk (F : SelbergClassFunction) (B : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ in atTop, ∀ D : ℝ, 1 ≤ D → 100 * D ≤ t →
      ∀ z ∈ closedBall (B + t * I : ℂ) (32 * D + 1),
        1 ≤ z.im ∧ ‖F.toFun z‖ ≤ t ^ (K * D) := by
  obtain ⟨K, hK, h⟩ := F.exists_norm_le_rpow_of_abs_re_le_abs_im
  obtain ⟨T, hT⟩ := h.exists
  refine ⟨2 * (K * (34 + |B|)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * T), eventually_ge_atTop (4 * |B|)] with t ht hb
  intro D hD hDt z hz
  rw [mem_closedBall, dist_eq_norm] at hz
  have hr := (abs_re_le_norm _).trans hz
  have hi := (abs_im_le_norm _).trans hz
  simp only [sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im, mul_I_re, mul_I_im,
    neg_zero, add_zero, zero_add, abs_le] at hr hi
  have hzi : 1 ≤ z.im := by linarith
  have hzr : |z.re| ≤ 32 * D + 1 + |B| := abs_le.mpr ⟨by linarith [neg_le_abs B],
    by linarith [le_abs_self B]⟩
  have he : |z.im| = z.im := abs_of_pos (by linarith)
  have hti : 1 ≤ t := by linarith
  refine ⟨hzi, (hT z (by rw [he]; linarith) (by rw [he]; linarith)).trans ?_⟩
  rw [mul_assoc (2 : ℝ), Real.rpow_mul (by linarith : 0 ≤ t), Real.rpow_two, he]
  refine (Real.rpow_le_rpow (by linarith) (by nlinarith : z.im ≤ t ^ 2) (by positivity)).trans ?_
  apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hti)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  nlinarith [abs_nonneg B]

/-- Fix a Selberg class function, a derivative order, a value `a`, a center abscissa `B` and
a positive scale `δ`. On every closed disk of radius `32D` centered at `B+it`, for sufficiently
large `t` and `1 ≤ D ≤ t/100`, the norm of the derivative minus `a` is bounded by
`δ exp(C D log t)` with one constant `C > 0`. -/
public theorem exists_norm_iteratedDeriv_sub_le_on_disk (F : SelbergClassFunction) (k : ℕ)
    (a : ℂ) (B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop, ∀ D : ℝ, 1 ≤ D → 100 * D ≤ t →
      ∀ z ∈ closedBall (B + t * I : ℂ) (32 * D),
        ‖iteratedDeriv k F.toFun z - a‖ ≤ δ * Real.exp (C * D * Real.log t) := by
  obtain ⟨K, hK, h⟩ := norm_le_in_disk F B
  refine ⟨1 + K, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop ((k.factorial + ‖a‖) / δ)] with t ht hδt
  intro D hD hDt z hz
  have ht₁ : 1 ≤ t := by linarith
  have ht₀ := zero_lt_one.trans_le ht₁
  have hball (w : ℂ) (hw : w ∈ closedBall z 1) := ht D hD hDt w (by
    rw [mem_closedBall] at hw hz ⊢
    exact (dist_triangle w z _).trans (by linarith))
  have hd : DifferentiableOn ℂ F.toFun (closedBall z 1) := by
    intro w hw
    have hne : w ≠ 1 := by
      have hi := (hball w hw).1
      rintro rfl
      norm_num at hi
    simpa only [iteratedDeriv_zero] using
      (F.analyticAt_iteratedDeriv 0 hne).differentiableAt.differentiableWithinAt
        (s := closedBall z 1)
  have hu := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k zero_lt_one
    (hd.diffContOnCl_ball (Set.Subset.refl _)) fun w hw ↦
      (hball w (sphere_subset_closedBall hw)).2
  rw [one_pow, div_one] at hu
  calc
    _ ≤ (↑k.factorial + ‖a‖) * t ^ (K * D) := by
      rw [add_mul]
      exact (norm_sub_le _ _).trans (add_le_add hu
        (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_rpow ht₁ (by positivity))))
    _ ≤ δ * t ^ D * t ^ (K * D) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [mul_comm δ]
      apply (div_le_iff₀ hδ).mp
      exact hδt.trans (by simpa using Real.rpow_le_rpow_of_exponent_le ht₁ hD)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add ht₀, Real.rpow_def_of_pos ht₀]
      congr 2
      ring

end MetaMathlibExt.SelbergClassFunction
