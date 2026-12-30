/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Integration by parts with a monotone factor

Factor the derivative of an oscillating function into a smooth weight and a monotone
real factor. Only the monotone factor needs to be separated from zero. The variation
of its reciprocal then costs at most twice the reciprocal separation.
-/

namespace intervalIntegral

open Set MeasureTheory
open scoped Interval

variable {a b B M : ℝ} {H H' : ℝ → ℝ} {f z z' A A' : ℝ → ℂ}

private lemma variation_le
    (hd : ∀ x ∈ [[a, b]], HasDerivAt H (H' x) x) (hc : ContinuousOn H' [[a, b]])
    (hs : (∀ x ∈ [[a, b]], 0 ≤ H' x) ∨ (∀ x ∈ [[a, b]], H' x ≤ 0))
    (h : ∀ x ∈ [[a, b]], |H x| ≤ B) :
    (∫ x in a..b, |H' x|) ≤ B + B := by
  have he := integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  have hv := (abs_sub (H b) (H a)).trans
    (add_le_add (h b right_mem_uIcc) (h a left_mem_uIcc))
  rcases hs with hs | hs
  · rw [integral_congr (g := H') (fun x hx ↦ abs_of_nonneg (hs x hx)), he]
    exact (le_abs_self _).trans hv
  · rw [integral_congr (g := fun x ↦ -H' x) (fun x hx ↦ abs_of_nonpos (hs x hx)),
      integral_neg, he]
    exact (neg_le_abs _).trans hv

/-- **Integration by parts with a separated monotone factor.** Let `a ≤ b`. On `[a,b]`,
suppose `H f = A z'`, where `z` has modulus one and `H`, `A`, and `z` have
continuous derivatives. If the real derivative of `H` has constant weak sign, `|H| ≥ B > 0`,
and `A` and its derivative have norms at most `M`, the integral of `f` has norm at most
`(4 + b - a) M / B`. -/
public theorem norm_integral_le_of_monotone_factor (hab : a ≤ b) (hB : 0 < B)
    (hd : ∀ x ∈ Icc a b, HasDerivAt H (H' x) x) (hc : ContinuousOn H' (Icc a b))
    (hs : (∀ x ∈ Icc a b, 0 ≤ H' x) ∨ (∀ x ∈ Icc a b, H' x ≤ 0))
    (h : ∀ x ∈ Icc a b, B ≤ |H x|)
    (hdA : ∀ x ∈ Icc a b, HasDerivAt A (A' x) x) (hcA : ContinuousOn A' (Icc a b))
    (hA : ∀ x ∈ Icc a b, ‖A x‖ ≤ M) (hA' : ∀ x ∈ Icc a b, ‖A' x‖ ≤ M)
    (hdz : ∀ x ∈ Icc a b, HasDerivAt z (z' x) x) (hcz : ContinuousOn z' (Icc a b))
    (hz : ∀ x ∈ Icc a b, ‖z x‖ = 1) (hf : ∀ x ∈ Icc a b, ↑(H x) * f x = A x * z' x) :
    ‖∫ x in a..b, f x‖ ≤ (4 + b - a) * M / B := by
  rw [← uIcc_of_le hab] at hd hc hs h hdA hcA hA hA' hdz hcz hz hf
  have hM := (norm_nonneg _).trans (hA a left_mem_uIcc)
  have hn (x) (hx : x ∈ [[a, b]]) : H x ≠ 0 := abs_pos.mp (hB.trans_le (h x hx))
  let w := fun x ↦ (H x)⁻¹
  let w' := fun x ↦ -H' x / H x ^ 2
  have hdw (x) (hx : x ∈ [[a, b]]) : HasDerivAt w (w' x) x := (hd x hx).inv (hn x hx)
  have hcw : ContinuousOn w' [[a, b]] :=
    hc.neg.div ((HasDerivAt.continuousOn hd).pow 2) (fun x hx ↦ pow_ne_zero 2 (hn x hx))
  have hw (x) (hx : x ∈ [[a, b]]) : |w x| ≤ B⁻¹ := by
    rw [show w x = (H x)⁻¹ from rfl, abs_inv]
    exact (inv_le_inv₀ (hB.trans_le (h x hx)) hB).mpr (h x hx)
  have hv : (∫ x in a..b, |w' x|) ≤ B⁻¹ + B⁻¹ := by
    refine variation_le hdw hcw ?_ hw
    rcases hs with hs | hs
    · exact Or.inr fun x hx ↦ div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hs x hx))
        (sq_nonneg _)
    · exact Or.inl fun x hx ↦ div_nonneg (neg_nonneg.mpr (hs x hx)) (sq_nonneg _)
  let u := fun x ↦ A x * (w x : ℂ)
  let u' := fun x ↦ A' x * (w x : ℂ) + A x * (w' x : ℂ)
  have hu (x) (hx : x ∈ [[a, b]]) : HasDerivAt u (u' x) x :=
    (hdA x hx).mul (hdw x hx).ofReal_comp
  have cu : ContinuousOn u' [[a, b]] :=
    (hcA.mul (Complex.continuous_ofReal.comp_continuousOn (HasDerivAt.continuousOn hdw))).add
      ((HasDerivAt.continuousOn hdA).mul (Complex.continuous_ofReal.comp_continuousOn hcw))
  have he : (∫ x in a..b, f x) = u b * z b - u a * z a - ∫ x in a..b, u' x * z x := by
    rw [← integral_mul_deriv_eq_deriv_mul hu hdz cu.intervalIntegrable hcz.intervalIntegrable]
    apply integral_congr
    intro x hx
    have hx0 := Complex.ofReal_ne_zero.mpr (hn x hx)
    simp only [u, w, Complex.ofReal_inv]
    field_simp
    linear_combination hf x hx
  have huend (x) (hx : x ∈ [[a, b]]) : ‖u x * z x‖ ≤ M * B⁻¹ := by
    rw [norm_mul, hz x hx, mul_one, show u x = _ * _ from rfl, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul (hA x hx) (hw x hx) (abs_nonneg _) hM
  have hmain : ‖∫ x in a..b, u' x * z x‖ ≤ (b - a) * (M * B⁻¹) + M * (B⁻¹ + B⁻¹) := by
    refine (norm_integral_le_integral_norm hab).trans ?_
    have ci := ((hcw.abs).const_mul M).intervalIntegrable (μ := volume)
    calc
      _ ≤ ∫ x in a..b, M * B⁻¹ + M * |w' x| := by
        refine integral_mono_on hab (cu.mul (HasDerivAt.continuousOn hdz)).norm.intervalIntegrable
          ((intervalIntegrable_const).add ci) ?_
        rw [← uIcc_of_le hab]
        intro x hx
        rw [norm_mul, hz x hx, mul_one]
        refine (norm_add_le _ _).trans ?_
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact add_le_add (mul_le_mul (hA' x hx) (hw x hx) (abs_nonneg _) hM)
          (mul_le_mul_of_nonneg_right (hA x hx) (abs_nonneg _))
      _ ≤ _ := by
        rw [integral_add intervalIntegrable_const ci, integral_const, smul_eq_mul,
          integral_const_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hv hM)
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (huend b right_mem_uIcc) (huend a left_mem_uIcc))) hmain).trans_eq ?_)
  ring

/-- **Splitting at a small factor.** Let `a ≤ b` and let `f` be continuous on `[a,b]` with
norm at most `M`. Suppose the absolute value of the derivative of `H` is at least `D > 0` there.
If the integral of `f` over each subinterval where `|H| ≥ B > 0` has norm at most `C`, its integral
on the whole interval has norm at most `2 C + 4 M B / D`, for `C ≥ 0`. -/
public theorem norm_integral_le_of_factor_deriv {D C : ℝ} (hab : a ≤ b) (hB : 0 < B)
    (hD : 0 < D) (hC : 0 ≤ C) (hd : ∀ x ∈ Icc a b, HasDerivAt H (H' x) x)
    (hl : ∀ x ∈ Icc a b, D ≤ |H' x|) (hc : ContinuousOn f (Icc a b))
    (hf : ∀ x ∈ Icc a b, ‖f x‖ ≤ M)
    (hout : ∀ u v, a ≤ u → u ≤ v → v ≤ b → (∀ x ∈ Icc u v, B ≤ |H x|) →
      ‖∫ x in u..v, f x‖ ≤ C) :
    ‖∫ x in a..b, f x‖ ≤ 2 * C + 4 * M * B / D := by
  have hM := (norm_nonneg _).trans (hf a (left_mem_Icc.mpr hab))
  by_cases h : ∀ x ∈ Icc a b, B ≤ |H x|
  · exact (hout a b le_rfl hab le_rfl h).trans (by linarith [show 0 ≤ 4 * M * B / D by positivity])
  push Not at h
  obtain ⟨y, hy, hsmall⟩ := h
  let δ := 2 * B / D
  have hδ : 0 < δ := by unfold δ; positivity
  have hnear {s t : ℝ} (hs : a ≤ s) (hst : s < t) (ht : t ≤ b)
      (h1 : |H s| < B) (h2 : |H t| < B) : t - s < δ := by
    have sub := Icc_subset_Icc hs ht
    obtain ⟨c, hct, hce⟩ := exists_hasDerivAt_eq_slope H H' hst
      ((HasDerivAt.continuousOn hd).mono sub) (fun x hx ↦ hd x (sub (mem_Icc_of_Ioo hx)))
    have hh := hl c (sub (mem_Icc_of_Ioo hct))
    rw [hce, abs_div, abs_of_pos (sub_pos.mpr hst), le_div_iff₀ (sub_pos.mpr hst)] at hh
    exact (lt_div_iff₀ hD).mpr (by linarith [abs_sub (H t) (H s)])
  let u := max a (y - δ)
  let v := min b (y + δ)
  have hau : a ≤ u := le_max_left _ _
  have hvb : v ≤ b := min_le_left _ _
  have huy : u ≤ y := max_le hy.1 (by linarith)
  have hyv : y ≤ v := le_min hy.2 (by linarith)
  have huv := huy.trans hyv
  have hleft : ‖∫ x in a..u, f x‖ ≤ C := by
    rcases hau.eq_or_lt with h | h
    · rw [← h, integral_same, norm_zero]; exact hC
    refine hout a u le_rfl hau (huy.trans hy.2) fun x hx ↦ ?_
    have hu : u = y - δ := max_eq_right (by
      exact le_of_not_gt fun h' ↦ (max_eq_left h'.le).not_gt h)
    have hxδ : x ≤ y - δ := hx.2.trans hu.le
    by_contra! hbad
    linarith [hnear hx.1 (by linarith : x < y) hy.2 hbad hsmall]
  have hright : ‖∫ x in v..b, f x‖ ≤ C := by
    rcases hvb.eq_or_lt with h | h
    · rw [h, integral_same, norm_zero]; exact hC
    refine hout v b (hy.1.trans hyv) hvb le_rfl fun x hx ↦ ?_
    have hv : v = y + δ := min_eq_right (by
      exact le_of_not_gt fun h' ↦ (min_eq_left h'.le).not_lt h)
    have hxδ : y + δ ≤ x := hv.ge.trans hx.1
    by_contra! hbad
    linarith [hnear hy.1 (by linarith : y < x) hx.2 hsmall hbad]
  have hmid : ‖∫ x in u..v, f x‖ ≤ 4 * M * B / D := by
    refine (norm_integral_le_of_norm_le_const (C := M) ?_).trans ?_
    · rw [uIoc_of_le huv]
      exact fun x hx ↦ hf x (Icc_subset_Icc hau hvb (Ioc_subset_Icc_self hx))
    · rw [abs_of_nonneg (sub_nonneg.mpr huv)]
      have hw : v - u ≤ 2 * δ := by
        linarith [show v ≤ y + δ from min_le_right _ _, show y - δ ≤ u from le_max_right _ _]
      exact (mul_le_mul_of_nonneg_left hw hM).trans_eq (by unfold δ; ring)
  have hi {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) : IntervalIntegrable f volume s t :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hst]; exact hc.mono (Icc_subset_Icc hs ht))
  rw [← integral_add_adjacent_intervals (hi le_rfl (hy.1.trans hyv) hvb)
      (hi (hy.1.trans hyv) hvb le_rfl),
    ← integral_add_adjacent_intervals (hi le_rfl hau (huv.trans hvb)) (hi hau huv hvb)]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hleft hmid)) hright).trans_eq (by ring))

end intervalIntegral
