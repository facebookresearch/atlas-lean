/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauDiskData
public import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauStaircase
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The left edge of the Landau contour

At depth `j` the distance to all the poles is at least `j+1`. The resulting denominator
cancels the growth of the disk radius in the pole count. The weight then yields a summable
bound for the translated vertical integrals.
-/

open Complex Metric

namespace MetaMathlibExt.HasLandauDiskBounds

variable {f : ℂ → ℂ} {A B E₂ E₁ T C d U V x : ℝ}

private lemma logDeriv_left_le (h : HasLandauDiskBounds f B E₂ E₁ T C) (hC : 0 < C)
    (ha : A + 1 ≤ E₂) (hab : A ≤ B) (hd : B - A + 1 ≤ d)
    {j : ℕ} {z : ℂ} (h₁ : A - j - 1 ≤ z.re) (h₂ : z.re ≤ A - j)
    (ht : T ≤ z.im) (hv : 100 * (d + j) ≤ z.im) (hn : f z ≠ 0) :
    ‖logDeriv f z‖ ≤ C * (1 + d) * Real.log z.im := by
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hd₁ : 1 ≤ d := by linarith
  have hl : 0 ≤ Real.log z.im := Real.log_nonneg (by linarith)
  obtain ⟨S, -, hs, hsum, herr⟩ := h z.im (d + j) ht (by linarith) hv
  have hz : z ∈ closedBall (B + z.im * I : ℂ) (2 * (d + j)) := by
    rw [mem_closedBall, dist_eq_norm]
    apply (norm_le_abs_re_add_abs_im _).trans
    simp only [sub_im, sub_re, add_re, add_im, mul_I_re, mul_I_im, ofReal_re, ofReal_im,
      neg_zero, add_zero, zero_add, sub_self, abs_zero]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let m := analyticOrderNatAt f
  have hp : ‖∑ w ∈ S, (m w : ℂ) / (z - w)‖ ≤ C * d * Real.log z.im := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ w ∈ S, (m w : ℝ) / (↑j + 1) := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        rw [norm_div, Complex.norm_natCast]
        have hlow : (j : ℝ) + 1 ≤ ‖z - w‖ := by
          apply le_trans _ (abs_re_le_norm _)
          rw [sub_re]
          linarith [(hs w hw).1, neg_le_abs (z.re - w.re)]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hlow
      _ ≤ _ := by
        rw [← Finset.sum_div, div_le_iff₀ (by positivity : 0 < (j : ℝ) + 1)]
        apply hsum.trans
        rw [show C * d * Real.log z.im * (j + 1) = C * (d * (j + 1)) * Real.log z.im by ring]
        gcongr
        nlinarith
  apply (norm_le_norm_sub_add _ (∑ w ∈ S, (m w : ℂ) / (z - w))).trans
  exact (add_le_add (herr z hz hn) hp).trans (by apply le_of_eq; ring)

private lemma log_shift_le {v t : ℝ} (hv : Real.exp 1 ≤ v) (ht : 0 < t) {j : ℕ}
    (hu : t ≤ v + 100 * j + 100) : Real.log t ≤ 101 * Real.log v * (j + 1) := by
  have hv₀ := (Real.exp_pos 1).trans_le hv
  have hv₁ : 1 ≤ v := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hv
  have hl : 1 ≤ Real.log v := by simpa using Real.log_le_log (Real.exp_pos 1) hv
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hq := Real.log_le_sub_one_of_pos (div_pos ht hv₀)
  rw [Real.log_div ht.ne' hv₀.ne'] at hq
  have hh : t / v ≤ 1 + 100 * (j + 1) := by
    rw [div_le_iff₀ hv₀]
    nlinarith
  nlinarith

/-- Under the disk estimates, assume `f` is analytic and nonzero for `re z ≤ A`, `U ≤ im z`,
where `A+1 ≤ E₂` and `A ≤ B`. If `U ≥ T`, `U ≥ exp 1` and `U ≥ 100d` for `d ≥ B-A+1`,
the height integral of `x^z f'/f` on this left line from `U` to `V ≥ U` is bounded by a
constant times `log V`, for real `x > 1` and `C > 0`. -/
public theorem exists_norm_left_integral_le (h : HasLandauDiskBounds f B E₂ E₁ T C)
    (hC : 0 < C) (hx : 1 < x) (ha : A + 1 ≤ E₂) (hab : A ≤ B) (hd : B - A + 1 ≤ d)
    (hu : 100 * d ≤ U) (ht : T ≤ U) (he : Real.exp 1 ≤ U)
    (hf : ∀ z : ℂ, z.re ≤ A → U ≤ z.im → AnalyticAt ℂ f z ∧ f z ≠ 0) :
    ∃ K : ℝ, ∀ V : ℝ, U ≤ V →
      ‖∫ t in U..V, (x : ℂ) ^ ((A : ℂ) + t * I) * logDeriv f (A + t * I)‖ ≤ K * Real.log V := by
  have hx₀ := zero_lt_one.trans hx
  have hi := inv_lt_one_of_one_lt₀ hx
  let b (j : ℕ) : ℝ := (j + 1) * x⁻¹ ^ j
  have hbs : Summable b := by
    have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1
      (by simpa [Real.norm_of_nonneg (inv_nonneg.mpr hx₀.le)] using hi : ‖x⁻¹‖ < 1)
    simpa [b, add_mul] using h₁.add (summable_geometric_of_lt_one (by positivity) hi)
  let K := x ^ A * (C * (1 + d)) * 101
  refine ⟨202 * (K * ∑' j, b j), fun V hv ↦ ?_⟩
  have hF (z : ℂ) (ha' : z.re ≤ A) (hu' : U ≤ z.im) :
      DifferentiableAt ℂ (fun z ↦ (x : ℂ) ^ z * logDeriv f z) z := by
    obtain ⟨hz, hn⟩ := hf z ha' hu'
    have hw : DifferentiableAt ℂ (fun z ↦ (x : ℂ) ^ z) z :=
      differentiableAt_id.const_cpow (.inl (ofReal_ne_zero.mpr hx₀.ne'))
    exact hw.mul (hz.deriv.fun_div hz hn).differentiableAt
  have hd₁ : 1 ≤ d := by linarith
  have hbound (j : ℕ) (z : ℂ) (h₁ : A - j - 1 ≤ z.re) (h₂ : z.re ≤ A - j)
      (h₃ : U + 100 * j ≤ z.im) (h₄ : z.im ≤ V + 100 * j + 100) :
      ‖(x : ℂ) ^ z * logDeriv f z‖ ≤ K * Real.log V * b j := by
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
    have hn := (hf z (by linarith) (by linarith)).2
    have hlog := logDeriv_left_le h hC ha hab hd h₁ h₂ (by linarith) (by linarith) hn
    have hshift := log_shift_le (he.trans hv) (by linarith : 0 < z.im) h₄
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx₀]
    apply (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx.le h₂)
      (hlog.trans (mul_le_mul_of_nonneg_left hshift (by positivity))) (norm_nonneg _)
      (by positivity)).trans
    rw [Real.rpow_sub_natCast hx₀.ne']
    unfold K b
    apply le_of_eq
    rw [inv_pow, div_eq_mul_inv]
    ring
  exact (norm_integral_le_of_summable_left_strips hv hF (hbs.mul_left (K * Real.log V))
    hbound).trans (by rw [tsum_mul_left]; apply le_of_eq; ring)

end MetaMathlibExt.HasLandauDiskBounds
