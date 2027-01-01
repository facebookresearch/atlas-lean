/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BurgessPolyaVinogradovCosine.Curvature
public import MathlibExt.NumberTheory.BurgessPolyaVinogradovCosine.ZetaLine
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# An explicit reciprocal zeta estimate

For `0 < δ ≤ 0.01` and `|t| ≥ 0.9`, we bound `‖ζ(1 + δ + it)‖` below by
`1 / (50 * (log (|t| + 3) + 2) ^ 3)`. A very negative real part of the logarithmic
derivative at twice the ordinate would put a Newton step strictly to the right, where
the elementary lower bound contradicts the quadratic Taylor error.
-/

open Complex Set
open scoped Topology

namespace MetaMathlibExt.ZetaTruncation

private theorem analytic {z : ℂ} (hz : 1 < z.re) : AnalyticAt ℂ riemannZeta z := by
  have hd : DifferentiableOn ℂ riemannZeta {s : ℂ | 1 < s.re} := fun s hs =>
    (differentiableAt_riemannZeta (by intro h; subst s; simp at hs)).differentiableWithinAt
  exact hd.analyticAt ((isOpen_lt continuous_const continuous_re).mem_nhds hz)

private theorem taylor {s w : ℂ} {C : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, 1 < (s + t * w).re ∧
      ‖deriv (deriv riemannZeta) (s + t * w)‖ ≤ C) :
    ‖riemannZeta (s + w) - (riemannZeta s + w * deriv riemannZeta s)‖ ≤ C * ‖w‖ ^ 2 / 2 := by
  let f (t : ℝ) := riemannZeta (s + t * w) + (1 - (t : ℂ)) * w *
    deriv riemannZeta (s + t * w) - (riemannZeta s + w * deriv riemannZeta s)
  let B (t : ℝ) := (t - t ^ 2 / 2) * C * ‖w‖ ^ 2
  have hB (t : ℝ) : HasDerivAt B ((1 - t) * C * ‖w‖ ^ 2) t := by
    have hd := (hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 2).div_const 2)
    convert (hd.mul_const C).mul_const (‖w‖ ^ 2) using 1
    norm_num
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f
      ((1 - (t : ℂ)) * w ^ 2 * deriv (deriv riemannZeta) (s + t * w)) t := by
    have ha := analytic (h t ht).1
    have h1 : HasDerivAt (fun z : ℂ => s + z * w) w t := by
      simpa using ((hasDerivAt_id' (t : ℂ)).mul_const w).const_add s
    have h2 := (ha.differentiableAt.hasDerivAt.comp (t : ℂ) h1).comp_ofReal
    have h3 := (ha.deriv.differentiableAt.hasDerivAt.comp (t : ℂ) h1).comp_ofReal
    have h4 := (((hasDerivAt_id' (t : ℂ)).const_sub 1).mul_const w).comp_ofReal
    convert (h2.add (h4.mul h3)).sub_const (riemannZeta s + w * deriv riemannZeta s) using 1
    · rfl
    · dsimp [Function.comp_def]; ring
  have he := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (f := f) (f' := deriv f) (B := B) (B' := fun t => (1 - t) * C * ‖w‖ ^ 2)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).differentiableAt.hasDerivAt.hasDerivWithinAt)
    (by simp [f, B]) hB (fun t ht => by
      have ht' := Ico_subset_Icc_self ht
      rw [(hf t ht').deriv, norm_mul, norm_mul, norm_pow, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.norm_of_nonneg (sub_nonneg.mpr ht'.2), mul_right_comm]
      gcongr
      · linarith [ht'.2]
      · exact (h t ht').2) (right_mem_Icc.mpr zero_le_one)
  simp only [f, B, Complex.ofReal_one, sub_self, zero_mul, one_mul, add_zero, one_pow] at he
  linarith

private theorem local_taylor {b t u : ℝ} (ht : 0.9 ≤ |t|) (hb : 0 < b) (hb' : b ≤ 0.004)
    (hu : u = t ∨ u = 2 * t) (he : 7 * (Real.log (|t| + 3) + 2) ^ 3 * b = 1)
    {s : ℂ} (hs : s.re = 1 + b) (hi : s.im = u) {w : ℂ} (hw : ‖w‖ ≤ 0.05) (hr : -b < w.re) :
    ‖riemannZeta (s + w) - (riemannZeta s + w * deriv riemannZeta s)‖ ≤ ‖w‖ ^ 2 / (14 * b) := by
  have ha : ∀ y ∈ Icc (0 : ℝ) 1, 1 < (s + y * w).re ∧
      ‖deriv (deriv riemannZeta) (s + y * w)‖ ≤ (Real.log (|t| + 3) + 2) ^ 3 := by
    intro y hy
    have hr' : 1 < (s + y * w).re := by
      rw [add_re, hs, re_ofReal_mul]
      rcases le_total 0 w.re with h | h <;> nlinarith [hy.1, hy.2]
    refine ⟨hr', curvature ht hr' ?_ ?_⟩
    · rw [add_re, hs, re_ofReal_mul]
      nlinarith [hy.1, hy.2, re_le_norm w]
    have ha : |(s + y * w).im - u| ≤ 0.05 := by
      rw [add_im, hi, add_sub_cancel_left, im_ofReal_mul, abs_mul, abs_of_nonneg hy.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hy.2).trans ((abs_im_le_norm w).trans hw)
    rcases hu with rfl | rfl
    · exact Or.inl ha
    · exact Or.inr ha
  apply (taylor ha).trans
  rw [le_div_iff₀ (by positivity)]
  exact le_of_eq (by linear_combination ‖w‖ ^ 2 * he)

private theorem twice_slope {b t : ℝ} (ht : 0.9 ≤ |t|) (hb : 0 < b) (hb' : b ≤ 0.004)
    (he : 7 * (Real.log (|t| + 3) + 2) ^ 3 * b = 1) {s : ℂ} (hs : s.re = 1 + b)
    (hi : s.im = 2 * t) :
    -0.1 ≤ b * (deriv riemannZeta s / riemannZeta s).re := by
  let z := deriv riemannZeta s / riemannZeta s
  let w := -z⁻¹
  by_contra! h
  change b * z.re < -0.1 at h
  have hz : z ≠ 0 := fun hz => by rw [hz, zero_re] at h; linarith
  have hg : deriv riemannZeta s ≠ 0 := fun hg => hz (by simp [z, hg])
  have hf := riemannZeta_ne_zero_of_one_lt_re (s := s) (by linarith)
  have hw : ‖w‖ ^ 2 < 10 * b * w.re := by
    unfold w
    rw [norm_neg, norm_inv, neg_re, inv_re, normSq_eq_norm_sq, inv_pow, ← one_div]
    have hp := norm_pos_iff.mpr hz
    field_simp
    linarith
  have hw0 : 0 < w.re := by nlinarith [sq_nonneg ‖w‖]
  have hwn : ‖w‖ ≤ 0.05 := by nlinarith [re_le_norm w]
  have htay := local_taylor ht hb hb' (Or.inr rfl) he hs hi hwn (by linarith)
  have hc : riemannZeta s + w * deriv riemannZeta s = 0 := by
    unfold w z
    field_simp
    ring
  rw [hc, sub_zero] at htay
  have hr : 1 < (s + w).re := by rw [add_re, hs]; linarith
  have hr' : (s + w).re ≤ 1.1 := by rw [add_re, hs]; linarith [re_le_norm w]
  have hlo := (vertical_lower hr (by linarith)).trans htay
  rw [div_le_div_iff₀ (by linarith) (by positivity)] at hlo
  rw [add_re, hs] at hlo hr'
  nlinarith [mul_nonneg (sq_nonneg ‖w‖) (show 0 ≤ 1.4 - (1 + 3 * (1 + b + w.re - 1)) by
    linarith)]

private theorem backwards {b δ t : ℝ} (hb : 0 < b) (hb' : b ≤ 0.004)
    (ht : 0.9 ≤ |t|) (he : 7 * (Real.log (|t| + 3) + 2) ^ 3 * b = 1)
    (hd : 0 < δ) (hd' : δ ≤ b) :
    7 * b / 50 ≤ ‖riemannZeta (↑(1 + δ : ℝ) + t * I)‖ := by
  let s (u : ℝ) := (↑(1 + b : ℝ) : ℂ) + u * I
  have hr (u : ℝ) : (s u).re = 1 + b := by simp [s]
  have hi (u : ℝ) : (s u).im = u := by simp [s]
  have h2 := twice_slope ht hb hb' he (hr (2 * t)) (hi _)
  let f := riemannZeta (s t)
  let g := deriv riemannZeta (s t)
  let d := b - δ
  have hv : b * (g / f).re ≤ 0.78 := by
    have hh := slope hb hb' t
    change 4 * b * (g / f).re + b * (deriv riemannZeta (s (2 * t)) /
      riemannZeta (s (2 * t))).re ≤ 3.003 at hh
    linarith
  have h0 : 0 ≤ d := sub_nonneg.mpr hd'
  have h1 : d ≤ b := sub_le_self b hd.le
  have hz : 1 < (s t).re := by rw [hr]; linarith
  have hf : f ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hz
  have hl := vertical_lower hz (by rw [hr]; linarith)
  rw [hr, add_sub_cancel_left] at hl
  have hw : ‖-(d : ℂ)‖ ≤ 0.05 := by rw [norm_neg, Complex.norm_of_nonneg h0]; linarith
  have he' := local_taylor ht hb hb' (Or.inl rfl) he (hr t) (hi _) hw
    (by rw [neg_re, ofReal_re]; unfold d; linarith)
  have hx : s t + -↑d = ↑(1 + δ : ℝ) + t * I := by unfold s d; push_cast; ring
  rw [hx, neg_mul, ← sub_eq_add_neg, norm_neg, Complex.norm_of_nonneg h0] at he'
  have hv' : d * (g / f).re ≤ 0.78 := by
    rcases le_total 0 (g / f).re with h | h <;> nlinarith
  have hm : 0.22 ≤ ‖1 - d * (g / f)‖ := by
    apply le_trans _ (re_le_norm _)
    rw [sub_re, one_re, re_ofReal_mul]
    linarith
  have hhi : b / (1 + 3 * b) * 0.22 ≤ ‖f - d * g‖ := by
    rw [show f - d * g = f * (1 - d * (g / f)) by field_simp, norm_mul]
    exact mul_le_mul hl hm (by norm_num) (norm_nonneg _)
  have he'' : d ^ 2 / (14 * b) ≤ b / 14 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hc : 7 * b / 50 + b / 14 ≤ b / (1 + 3 * b) * 0.22 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
  have hn := (norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).le.trans he')
  change ‖f - d * g‖ - _ ≤ _ at hn
  linarith

/-- An explicit lower bound for zeta at `1 + δ + it`, when `0 < δ ≤ 0.01` and
`0.9 ≤ |t|`. No continuation across the line of real part one is needed. -/
public theorem lower {δ t : ℝ} (hd : 0 < δ) (hd' : δ ≤ 0.01) (ht : 0.9 ≤ |t|) :
    1 / (50 * (Real.log (|t| + 3) + 2) ^ 3) ≤ ‖riemannZeta (↑(1 + δ : ℝ) + t * I)‖ := by
  let L := Real.log (|t| + 3) + 2
  have hL : 3.35 ≤ L := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3.9)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_four_eq] at hh
    unfold L
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 3.9)
      (by linarith : 3.9 ≤ |t| + 3)]
  have hp : 0 < L := by linarith
  let b := 1 / (7 * L ^ 3)
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 0.004 := by
    unfold b
    rw [div_le_iff₀ (by positivity)]
    linarith [show 3.35 ^ 3 ≤ L ^ 3 by gcongr]
  have he : 7 * L ^ 3 * b = 1 := by unfold b; field_simp
  rw [show 1 / (50 * (Real.log (|t| + 3) + 2) ^ 3) = 7 * b / 50 by
    change 1 / (50 * L ^ 3) = _; unfold b; field_simp]
  rcases le_total δ b with h | h
  · exact backwards hb hb' ht he hd h
  have hr : (↑(1 + δ : ℝ) + t * I).re = 1 + δ := by simp
  refine le_trans ?_ (vertical_lower (s := ↑(1 + δ : ℝ) + t * I) (by linarith) (by linarith))
  rw [hr, add_sub_cancel_left, le_div_iff₀ (by positivity)]
  nlinarith

end MetaMathlibExt.ZetaTruncation
