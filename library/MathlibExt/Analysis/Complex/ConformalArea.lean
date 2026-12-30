/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.DiskMoments
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Area estimates for injective holomorphic maps

The Jacobian is the squared modulus of the complex derivative. The weight `1 / ‖z‖²`
turns the area estimate into one for the logarithmic derivative.
-/

public section

open Metric Set MeasureTheory Real

namespace Complex

variable {f : ℂ → ℂ} {S : Set ℂ} {a b : ℝ}

private lemma det_complex_mul (c : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  change LinearMap.det ((LinearMap.toSpanSingleton ℂ ℂ c).restrictScalars ℝ) = _
  have he : LinearMap.toSpanSingleton ℂ ℂ c = c • LinearMap.id := by
    ext
    simp [LinearMap.toSpanSingleton, mul_comm]
  rw [LinearMap.det_restrictScalars, he, LinearMap.det_smul, LinearMap.det_id,
    Module.finrank_self, pow_one, mul_one, Algebra.norm_complex_eq]
  exact normSq_eq_norm_sq _

/-- Let `S` be measurable and `f` injective on `S` and complex differentiable at every
point of `S`. For any real-valued `g`, its integral over the image equals the integral
of `‖f'(z)‖² g(f(z))` over `S`. -/
theorem integral_image_eq_integral_norm_deriv_sq_mul (hs : MeasurableSet S)
    (hf : ∀ z ∈ S, DifferentiableAt ℂ f z) (hi : InjOn f S) (g : ℂ → ℝ) :
    ∫ z in f '' S, g z = ∫ z in S, ‖deriv f z‖ ^ 2 * g (f z) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (f' := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ)
    (fun z hz => ((hf z hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) hi]
  simp only [det_complex_mul, abs_of_nonneg (sq_nonneg (_ : ℝ)), smul_eq_mul]

/-- Let `S` be measurable and `f` injective on `S` and complex differentiable at every
point of `S`. If `b ≥ 0` and `‖f(z)‖ ≤ b` throughout `S`, the integral of `‖f'‖²` over
`S` is at most `π b²`. -/
theorem integral_norm_deriv_sq_le (hs : MeasurableSet S)
    (hf : ∀ z ∈ S, DifferentiableAt ℂ f z) (hi : InjOn f S) (hb : 0 ≤ b)
    (h : ∀ z ∈ S, ‖f z‖ ≤ b) :
    ∫ z in S, ‖deriv f z‖ ^ 2 ≤ π * b ^ 2 := by
  have he := integral_image_eq_integral_norm_deriv_sq_mul hs hf hi (fun _ => 1)
  simp only [setIntegral_const, smul_eq_mul, mul_one] at he
  rw [← he]
  have hsub : f '' S ⊆ closedBall (0 : ℂ) b := image_subset_iff.mpr fun z hz =>
    mem_closedBall_zero_iff.mpr (h z hz)
  refine (measureReal_mono hsub (isCompact_closedBall _ _).measure_lt_top.ne).trans_eq ?_
  rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hb]
  simp [mul_comm]

private lemma integral_inv_sq_annulus (ha : 0 < a) (hab : a ≤ b) :
    ∫ z in {z : ℂ | ‖z‖ ∈ Ioc a b}, 1 / ‖z‖ ^ 2 = 2 * π * Real.log (b / a) := by
  have hc : ContinuousOn (fun z : ℂ => 1 / ‖z‖ ^ 2) {z | ‖z‖ ∈ Icc a b} :=
    continuousOn_const.div (by fun_prop) fun z hz => pow_ne_zero _ (ha.trans_le hz.1).ne'
  rw [integral_annulus_eq_circleAverage ha.le hab hc, smul_eq_mul, ← integral_inv
    (by rw [uIcc_of_le hab]; exact fun h => (not_le.mpr ha) h.1)]
  congr 1
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le hab] at hr
  have hr0 := ha.trans_le hr.1
  have he : circleAverage (fun z : ℂ => 1 / ‖z‖ ^ 2) 0 r = 1 / r ^ 2 := by
    refine (circleAverage_congr_sphere (f₂ := fun _ => 1 / r ^ 2) ?_).trans
      (circleAverage_const _ _ _)
    intro z hz
    have hn : ‖z‖ = r := by simpa [mem_sphere, abs_of_pos hr0] using hz
    simp [hn]
  rw [he, smul_eq_mul]
  field_simp

/-- Let `S` be measurable and `f` injective on `S` and complex differentiable at every
point of `S`. If `0 < a ≤ b` and `a < ‖f(z)‖ ≤ b` throughout `S`, the integral of
`‖f'(z) / f(z)‖²` over `S` is at most `2π log(b / a)`. -/
theorem integral_norm_logDeriv_sq_le (hs : MeasurableSet S)
    (hf : ∀ z ∈ S, DifferentiableAt ℂ f z) (hi : InjOn f S) (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ z ∈ S, ‖f z‖ ∈ Ioc a b) :
    ∫ z in S, ‖deriv f z / f z‖ ^ 2 ≤ 2 * π * Real.log (b / a) := by
  let T := {z : ℂ | ‖z‖ ∈ Icc a b}
  have ht : IsCompact T := (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) (fun _ hz => mem_closedBall_zero_iff.mpr hz.2)
  have hc : ContinuousOn (fun z : ℂ => 1 / ‖z‖ ^ 2) T :=
    continuousOn_const.div (by fun_prop) fun z hz => pow_ne_zero _ (ha.trans_le hz.1).ne'
  have hm : f '' S ⊆ {z : ℂ | ‖z‖ ∈ Ioc a b} := image_subset_iff.mpr h
  rw [← integral_inv_sq_annulus ha hab]
  refine le_trans (le_of_eq ?_) (setIntegral_mono_set
    ((hc.integrableOn_compact ht).mono_set (fun _ hz => Ioc_subset_Icc_self hz))
    (Filter.Eventually.of_forall fun _ => by dsimp; positivity) (Filter.Eventually.of_forall hm))
  rw [integral_image_eq_integral_norm_deriv_sq_mul hs hf hi]
  simp only [norm_div, div_pow, mul_one_div]

end Complex
