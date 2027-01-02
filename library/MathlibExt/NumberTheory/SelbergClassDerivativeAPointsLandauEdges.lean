/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Uniform horizontal integrals near simple poles

The integral of the Cauchy kernel is a difference of principal logarithms. The imaginary
part of the argument is constant and nonzero throughout the segment. Only the distances
to the two endpoints, not the distance to the whole segment, enter the estimate.
-/

open Complex MeasureTheory Set

namespace MetaMathlibExt

private lemma log_dist_sub_le {z v : ℂ} (hz : 1 ≤ ‖z‖) (hv : 1 ≤ ‖v‖) :
    Real.log ‖z‖ - Real.log ‖v‖ ≤ ‖z - v‖ := by
  have hz' := zero_lt_one.trans_le hz
  have hv' := zero_lt_one.trans_le hv
  rw [← Real.log_div hz'.ne' hv'.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos hz' hv')).trans
  rw [sub_le_iff_le_add, div_le_iff₀ hv']
  nlinarith [norm_sub_norm_le z v, mul_le_mul_of_nonneg_left hv (norm_nonneg (z - v))]

private lemma norm_integral_inv_sub_le {A B T : ℝ} {w : ℂ}
    (ha : A + 1 ≤ w.re) (hb : w.re + 1 ≤ B) (ht : T ≠ w.im) :
    ‖∫ t in A..B, ((t : ℂ) + T * I - w)⁻¹‖ ≤ |B - A| + 2 * Real.pi := by
  let p (t : ℝ) := (t : ℂ) + T * I - w
  have hi (t : ℝ) : (p t).im ≠ 0 := by simpa [p] using sub_ne_zero.mpr ht
  have hn (t : ℝ) : p t ≠ 0 := fun h ↦ hi t (by rw [h, zero_im])
  have hd (t : ℝ) : HasDerivAt (fun u ↦ log (p u)) (p t)⁻¹ t := by
    have h : HasDerivAt (fun z : ℂ ↦ z + T * I - w) 1 (t : ℂ) :=
      ((hasDerivAt_id' _).add_const _).sub_const _
    simpa only [one_div, p] using (h.clog (mem_slitPlane_iff.mpr (.inr (hi t)))).comp_ofReal
  have hc : Continuous fun t ↦ (p t)⁻¹ := (show Continuous p by unfold p; fun_prop).inv₀ hn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) (hc.intervalIntegrable A B)]
  have hl : 1 ≤ ‖p A‖ := by
    apply le_trans _ (abs_re_le_norm _)
    simp only [p, sub_re, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
    linarith [neg_le_abs (A - w.re)]
  have hr : 1 ≤ ‖p B‖ := by
    apply le_trans _ (abs_re_le_norm _)
    simp only [p, sub_re, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
    linarith [le_abs_self (B - w.re)]
  have he : ‖p B - p A‖ = |B - A| := by simp [p, ← ofReal_sub, Real.norm_eq_abs]
  apply (norm_le_abs_re_add_abs_im _).trans
  rw [sub_re, log_re, log_re, sub_im, log_im, log_im]
  apply add_le_add
  · rw [abs_le]
    have h₁ := log_dist_sub_le hl hr
    rw [norm_sub_rev (p A) (p B)] at h₁
    exact ⟨by linarith, (log_dist_sub_le hr hl).trans he.le⟩
  · exact (abs_sub _ _).trans (by linarith [abs_arg_le_pi (p A), abs_arg_le_pi (p B)])

/-- For real `x > 1`, the integral of `x^z / (z - w)` along a horizontal segment `[A,B]+iT`
is bounded uniformly in the height and pole, provided `A+1 ≤ re w ≤ B-1` and `im w ≠ T`.
No positive uniform separation of `im w` from `T` is required. -/
public theorem exists_norm_integral_cpow_div_sub_le {x : ℝ} (hx : 1 < x) (A B : ℝ) :
    ∃ C : ℝ, ∀ T : ℝ, ∀ w : ℂ, A + 1 ≤ w.re → w.re + 1 ≤ B → T ≠ w.im →
      ‖∫ t in A..B, (x : ℂ) ^ ((t : ℂ) + T * I) / ((t : ℂ) + T * I - w)‖ ≤ C := by
  have hx₀ := zero_lt_one.trans hx
  let W (z : ℂ) := (x : ℂ) ^ z
  let L := ‖log (x : ℂ)‖ * x ^ B
  have hW : Differentiable ℂ W := differentiable_id.const_cpow (.inl (ofReal_ne_zero.mpr hx₀.ne'))
  have hbound (z : ℂ) (hz : z.re ≤ B) : ‖W z‖ ≤ x ^ B := by
    unfold W
    rw [norm_cpow_eq_rpow_re_of_pos hx₀]
    exact Real.rpow_le_rpow_of_exponent_le hx.le hz
  have hder (z : ℂ) (hz : z.re ≤ B) : ‖deriv W z‖ ≤ L := by
    unfold W
    rw [deriv_const_cpow_id, norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound z hz) (norm_nonneg _)
  refine ⟨L * |B - A| + x ^ B * (|B - A| + 2 * Real.pi), fun T w ha hb ht ↦ ?_⟩
  let p (t : ℝ) := (t : ℂ) + T * I
  have hp : Continuous p := by unfold p; fun_prop
  have hn (t : ℝ) : p t - w ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    exact ht (by simpa [p] using congrArg im h)
  let G (t : ℝ) := W (p t) / (p t - w)
  let H (t : ℝ) := W w * (p t - w)⁻¹
  have hG : Continuous G := (hW.continuous.comp hp).div (hp.sub continuous_const) hn
  have hH : Continuous H := continuous_const.mul ((hp.sub continuous_const).inv₀ hn)
  have he (t : ℝ) (h : t ∈ uIoc A B) : ‖G t - H t‖ ≤ L := by
    rw [uIoc_of_le (by linarith : A ≤ B)] at h
    have htB : (p t).re ≤ B := by simpa [p] using h.2
    have hdiff := Convex.norm_image_sub_le_of_norm_deriv_le (f := W)
      (fun z _ ↦ hW z) hder (convex_halfSpace_re_le B) (x := w) (y := p t)
      (by change w.re ≤ B; linarith) htB
    unfold G H
    rw [← div_eq_mul_inv, ← sub_div, norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr (hn t))).mpr hdiff
  have h₁ := intervalIntegral.norm_integral_le_of_norm_le_const he
  rw [intervalIntegral.integral_sub (hG.intervalIntegrable A B) (hH.intervalIntegrable A B)] at h₁
  have h₂ : ‖∫ t in A..B, H t‖ ≤ x ^ B * (|B - A| + 2 * Real.pi) := by
    unfold H
    rw [intervalIntegral.integral_const_mul, norm_mul]
    exact mul_le_mul (hbound w (by linarith)) (norm_integral_inv_sub_le ha hb ht)
      (norm_nonneg _) (by positivity)
  exact (norm_le_norm_sub_add (∫ t in A..B, G t) (∫ t in A..B, H t)).trans (add_le_add h₁ h₂)

end MetaMathlibExt
