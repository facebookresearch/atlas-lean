/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.VerticalError
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A single pole to the left of the imaginary axis

For a pole at `-b` with `0 < re b ≤ 2` and `|im b| ≤ 2`, split the exponential divided by
`w + b` into an entire divided difference and a multiple of the reciprocal. At height
`R ≥ max 4 (exp (2l))` with `l ≥ 0`, the first part gives a bounded vertical error. The
second part contributes at most a constant plus `2π exp(-l re b) / ‖b‖²`.
-/

public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Complex Set Filter
open scoped Topology

variable {l R : ℝ} {b : ℂ}

private lemma norm_dslope_error (hl : 0 ≤ l) (hR : 4 ≤ R) (hE : Real.exp (2 * l) ≤ R)
    (hb : 0 < b.re) (hb' : b.re ≤ 2) (hi : |b.im| ≤ 2) :
    ‖verticalError R (dslope (fun w => exp (l * w)) (-b))‖ ≤ 28 := by
  let f := fun w : ℂ => exp (l * w)
  let g := dslope f (-b)
  have hg : DifferentiableOn ℂ g univ :=
    (differentiableOn_dslope univ_mem).mpr (by unfold f; fun_prop)
  have hbound (w : ℂ) (hw : 1 ≤ ‖w + b‖) : ‖g w‖ ≤ Real.exp (l * w.re) + 1 := by
    have he : (w + b) * g w = f w - f (-b) := by
      simpa only [smul_eq_mul, sub_neg_eq_add] using sub_smul_dslope f (-b) w
    have hle : ‖f (-b)‖ ≤ 1 := by
      simp only [f, norm_exp, mul_re, ofReal_re, neg_re, ofReal_im, zero_mul, sub_zero]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hl (neg_nonpos.mpr hb.le))
    refine (le_mul_of_one_le_left (norm_nonneg (g w)) hw).trans ?_
    rw [← norm_mul, he]
    exact (norm_sub_le _ _).trans (add_le_add (by simp [f, norm_exp]) hle)
  have hhor (x) (hx : x ∈ Icc (-3 : ℝ) 2) (y : ℝ) (hy : |y| = R) :
      ‖g (x + y * I)‖ ≤ 2 * R := by
    have hw : 1 ≤ ‖(x : ℂ) + y * I + b‖ := by
      refine le_trans ?_ (abs_im_le_norm _)
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero,
        zero_add, add_zero]
      linarith [abs_sub (y + b.im) b.im, add_sub_cancel_right y b.im,
        show |(y + b.im) - b.im| = |y| by simp]
    refine (hbound _ hw).trans ?_
    have he : Real.exp (l * ((x : ℂ) + y * I).re) ≤ R := by
      refine le_trans (Real.exp_le_exp.mpr ?_) hE
      simp
      nlinarith [hx.2]
    linarith
  have hleft : ‖vertical R (-3) g‖ ≤ Real.pi * 2 := by
    refine norm_vertical_le_const (by linarith) (by norm_num) (by norm_num) fun y _ => ?_
    refine (hbound _ (le_trans ?_ (abs_re_le_norm _))).trans ?_
    · simp
      linarith [neg_le_abs (-3 + b.re)]
    · have : l * (((-3 : ℝ) : ℂ) + y * I).re ≤ 0 := by simp; linarith
      linarith [Real.exp_le_one_iff.mpr this]
  refine (vertical_deriv_bound (by norm_num) (by norm_num) (by linarith) isOpen_univ
    (subset_univ _) hg hhor).trans ?_
  have h : 2 * (2 * R) * |(2 : ℝ) - -3| / R ^ 2 ≤ 20 := by
    rw [div_le_iff₀ (pow_pos (by linarith) _)]
    norm_num
    nlinarith
  linarith [Real.pi_lt_four]

/-- For `l ≥ 0`, `R ≥ 4`, `exp(2l) ≤ R`, `0 < re b ≤ 2`, and `|im b| ≤ 2`, the norm of
the vertical error of `exp(l w) / (w + b)` is at most `32 + 2π exp(-l re b) / ‖b‖²`. -/
theorem norm_pole_error (hl : 0 ≤ l) (hR : 4 ≤ R) (hE : Real.exp (2 * l) ≤ R)
    (hb : 0 < b.re) (hb' : b.re ≤ 2) (hi : |b.im| ≤ 2) :
    ‖verticalError R (fun w => (w + b)⁻¹ * exp (l * w))‖ ≤
      32 + 2 * Real.pi * Real.exp (-l * b.re) / ‖b‖ ^ 2 := by
  let f := fun w : ℂ => exp (l * w)
  let g := dslope f (-b)
  let q := fun w : ℂ => (w + b)⁻¹
  have h0 : (0 : ℂ) + b ≠ 0 := by
    intro h
    have := congrArg re h
    simp at this
    linarith
  have h2 (w : ℂ) (hw : w.re = 2) : 1 ≤ ‖w + b‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [add_re, hw]
    linarith
  have hn (w : ℂ) (hw : w.re = 2) : w + b ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans_le (h2 w hw))
  have he (w : ℂ) (hw : w + b ≠ 0) : (w + b)⁻¹ * exp (l * w) = g w + f (-b) * q w := by
    have e : (w + b) * g w = f w - f (-b) := by
      simpa only [smul_eq_mul, sub_neg_eq_add] using sub_smul_dslope f (-b) w
    change (w + b)⁻¹ * f w = g w + f (-b) * (w + b)⁻¹
    field_simp
    linear_combination -e
  have hg : Differentiable ℂ g :=
    differentiableOn_univ.mp ((differentiableOn_dslope univ_mem).mpr (by unfold f; fun_prop))
  have hq : HasDerivAt q (-1 / b ^ 2) 0 := by
    simpa [q] using! (((hasDerivAt_id' (0 : ℂ)).add_const b).inv h0)
  have hc : Continuous fun t : ℝ => q (2 + t * I) :=
    Continuous.inv₀ (by fun_prop) (fun _ => hn _ (by simp))
  have hnear : (fun w => (w + b)⁻¹ * exp (l * w)) =ᶠ[𝓝 0] fun w => g w + f (-b) * q w :=
    ((continuousAt_id.add_const b).eventually_ne h0).mono he
  rw [verticalError_congr hnear (fun w hw => he w (hn w hw)),
    verticalError_add (hg 0) (hq.differentiableAt.const_mul _)
      (hg.continuous.comp (by fun_prop))
      (continuous_const.mul hc), verticalError_const_mul]
  have hq' : ‖vertical R 2 q‖ ≤ Real.pi * 1 := by
    refine norm_vertical_le_const (by linarith) (by norm_num) zero_le_one fun y _ => ?_
    unfold q
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (h2 _ (by simp))
  have hfe : ‖f (-b)‖ = Real.exp (-l * b.re) := by simp [f, norm_exp]
  have hf1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) hb.le)
  refine (norm_add_le _ _).trans ((add_le_add (norm_dslope_error hl hR hE hb hb' hi)
    le_rfl).trans ?_)
  rw [norm_mul, hfe, verticalError, hq.deriv]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (norm_sub_le _ _) (Real.exp_pos _).le)).trans ?_
  rw [mul_add]
  have ht := mul_le_mul_of_nonneg_right hf1 (norm_nonneg (vertical R 2 q))
  rw [one_mul] at ht
  have heq : Real.exp (-l * b.re) * ‖2 * (Real.pi : ℂ) * (-1 / b ^ 2)‖ =
      2 * Real.pi * Real.exp (-l * b.re) / ‖b‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_div, norm_neg, norm_one, norm_pow, norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
    ring
  linarith [Real.pi_lt_four]

end MathlibExt.NumberTheory.ShiftedZetaMoments
