/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A compact frequency window

A nonnegative bump of mass two concentrated on `[-1/100, 1/100]` has Fourier transform of
modulus at least one on `[-2, 2]`. Its autocorrelation vanishes outside `[-1/50, 1/50]`.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMoment

open Set Filter MeasureTheory Complex
open scoped Real FourierTransform SchwartzMap ContDiff ComplexConjugate

private def bump : ContDiffBump (0 : ℝ) := ⟨1 / 200, 1 / 100, by norm_num, by norm_num⟩

/-- The normalized bump of mass two evaluated at `x + a`, regarded as a Schwartz function. -/
public def windowAt (a : ℝ) : 𝓢(ℝ, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun x : ℝ ↦ ↑(2 * bump.normed volume (x + a)))
    (by
      have h := (bump.hasCompactSupport_normed (μ := volume)).comp_homeomorph
        (Homeomorph.addRight a)
      exact h.comp_left (g := fun x : ℝ ↦ (↑(2 * x) : ℂ)) (by simp))
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      (bump.contDiff_normed.comp (contDiff_id.add contDiff_const))))

private lemma windowAt_apply (a x : ℝ) :
    windowAt a x = ↑(2 * bump.normed volume (x + a)) := rfl

/-- The translated window vanishes for `|x + a| ≥ 1/100`, by `ContDiffBump.zero_of_le_dist`
and `ContDiffBump.normed_def`. -/
public lemma windowAt_zero {a x : ℝ} (h : 1 / 100 ≤ |x + a|) : windowAt a x = 0 := by
  have hz : bump (x + a) = 0 := bump.zero_of_le_dist (by simpa [bump, Real.dist_eq] using h)
  simp [windowAt_apply, ContDiffBump.normed_def, hz]

/-- Translating the bump by evaluating it at `x + a` multiplies its Fourier transform at `w`
by `exp(2πiaw)`. This is a corollary of `VectorFourier.fourierIntegral_comp_add_right`. -/
public lemma windowAt_fourier (a w : ℝ) :
    𝓕 (windowAt a) w = cexp (↑(2 * π * a * w) * I) * 𝓕 (windowAt 0) w := by
  have he : ⇑(windowAt a) = ⇑(windowAt 0) ∘ (fun x ↦ x + a) := by
    funext x
    simp only [Function.comp_apply, windowAt_apply, add_zero]
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, he]
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right
    Real.fourierChar volume (innerₗ ℝ) (⇑(windowAt 0)) a) w
  change 𝓕 (⇑(windowAt 0) ∘ (fun x ↦ x + a)) w =
    Real.fourierChar ((innerₗ ℝ) a w) • 𝓕 (⇑(windowAt 0)) w at h
  simpa only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, innerₗ_apply_apply,
    Real.inner_apply, mul_comm w a, mul_assoc] using h

/-- At every frequency `w` with `|w| ≤ 2`, the Fourier transform of `windowAt 0` has
norm at least one. -/
public lemma one_le_norm_fourier_windowAt {w : ℝ} (hw : |w| ≤ 2) :
    1 ≤ ‖𝓕 (windowAt 0) w‖ := by
  let f (x : ℝ) := cexp (↑(-2 * π * x * w) * I) * windowAt 0 x
  have hi : Integrable f := by
    apply (windowAt 0).integrable.bdd_mul (c := 1)
    · exact (show Continuous (fun x : ℝ ↦ cexp (↑(-2 * π * x * w) * I)) by
        fun_prop).aestronglyMeasurable
    · exact Eventually.of_forall fun _ ↦ (norm_exp_ofReal_mul_I _).le
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  refine (le_trans ?_ (Complex.re_le_norm (∫ x, f x)))
  change 1 ≤ RCLike.re (∫ x, f x)
  rw [← integral_re hi, ← bump.integral_normed (μ := volume)]
  refine integral_mono bump.integrable_normed hi.re fun x ↦ ?_
  change bump.normed volume x ≤ (f x).re
  unfold f
  rw [windowAt_apply, add_zero, mul_comm, re_ofReal_mul, exp_ofReal_mul_I_re]
  by_cases hx : 1 / 100 ≤ |x|
  · have hz : bump x = 0 := bump.zero_of_le_dist (by simpa [bump, Real.dist_eq] using hx)
    simp [ContDiffBump.normed_def, hz]
  have hc : 1 / 2 ≤ Real.cos (-2 * π * x * w) := by
    rw [← Real.cos_pi_div_three, ← Real.cos_abs (-2 * π * x * w)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine le_trans (b := 2 * π * (1 / 100) * 2) ?_ (by linarith [Real.pi_pos])
    gcongr
    exact (not_le.mp hx).le
  nlinarith [mul_le_mul_of_nonneg_left hc (bump.nonneg_normed (μ := volume) x)]

/-- Autocorrelation of the frequency bump, written as a convolution using its symmetry. -/
public def window : 𝓢(ℝ, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (windowAt 0) (windowAt 0)

/-- For real `a, b`, the value of `window` at `a - b` equals the integral over the
real line of `windowAt a` times the complex conjugate of `windowAt b`. -/
public lemma window_eq (a b : ℝ) :
    window (a - b) = ∫ x : ℝ, windowAt a x * conj (windowAt b x) := by
  rw [window, SchwartzMap.convolution_apply, MeasureTheory.convolution,
    ← integral_add_right_eq_self _ a]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [ContinuousLinearMap.mul_apply', windowAt_apply, add_zero, conj_ofReal]
  rw [show a - b - (x + a) = -(x + b) by ring, bump.normed_neg]

/-- The correlation window vanishes at every `x` with `|x| ≥ 1/50`. -/
public lemma window_zero {x : ℝ} (hx : 1 / 50 ≤ |x|) : window x = 0 := by
  have he : (fun y : ℝ ↦ windowAt x y * conj (windowAt 0 y)) = fun _ ↦ 0 := by
    funext y
    rcases le_or_gt (1 / 100) |y + x| with h | h
    · simp [windowAt_zero h]
    have h' : 1 / 100 ≤ |y + 0| := by
      rw [add_zero]
      have ht := abs_sub (y + x) y
      rw [add_sub_cancel_left] at ht
      linarith
    rw [windowAt_zero h', map_zero, mul_zero]
  have h := window_eq x 0
  rw [sub_zero, he, integral_zero] at h
  exact h

end MetaMathlibExt.ZetaTwelfthMoment
