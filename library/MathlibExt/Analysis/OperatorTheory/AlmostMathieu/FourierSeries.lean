/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.Chambers

/-!
# Fourier series of continuous functions of period one

Fourier inversion for summable coefficients, uniqueness, and the Riemann-Lebesgue lemma, for
continuous functions on the line with period one.
-/

@[expose] public section

open Filter Topology Complex Set MeasureTheory

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

/-- The Fourier coefficient `∫₀¹ exp (-2 π i k x) f x dx` of index `k`. -/
noncomputable def fc (f : ℝ → ℂ) (k : ℤ) : ℂ := ∫ x in (0 : ℝ)..1, ex (-(k * x)) * f x

/-- **Fourier inversion.** Let `f : ℝ → ℂ` be continuous and `1`-periodic, with absolutely summable
Fourier coefficients `fc f k`. Then the series `∑ₖ fc f k * ex (k x)` over `k ∈ ℤ` has the sum `f x`
at every real `x`. -/
theorem hasSum_fc {f : ℝ → ℂ} (hf : Continuous f) (hp : Function.Periodic f 1)
    (hs : Summable fun k ↦ ‖fc f k‖) (x : ℝ) :
    HasSum (fun k : ℤ ↦ fc f k * ex (k * x)) (f x) := by
  have hlift : Continuous (hp.lift : AddCircle (1 : ℝ) → ℂ) :=
    continuous_coinduced_dom.mpr hf
  set F : C(AddCircle (1 : ℝ), ℂ) := ⟨hp.lift, hlift⟩ with hF
  have hFx : ∀ y : ℝ, F (y : AddCircle (1 : ℝ)) = f y := fun y ↦ hp.lift_coe y
  have hcoef : ∀ k : ℤ, fourierCoeff F k = fc f k := by
    intro k
    rw [fourierCoeff_eq_intervalIntegral _ k 0, zero_add, div_one, one_smul, fc]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [hFx, fourier_coe_apply, smul_eq_mul, ex]
    congr 2
    push_cast
    ring
  have h1 := has_pointwise_sum_fourier_series_of_summable (f := F)
    (Summable.of_norm (by simpa only [hcoef] using hs)) (x : AddCircle (1 : ℝ))
  rw [hFx] at h1
  convert h1 using 2 with k
  rw [hcoef, fourier_coe_apply, smul_eq_mul, ex]
  congr 2
  push_cast
  ring

/-- A continuous `1`-periodic function `f : ℝ → ℂ` all of whose Fourier coefficients `fc f k` vanish
is zero. -/
theorem eq_zero_of_fc_eq_zero {f : ℝ → ℂ} (hf : Continuous f) (hp : Function.Periodic f 1)
    (h : ∀ k, fc f k = 0) (x : ℝ) : f x = 0 := by
  have h1 := hasSum_fc hf hp (by simp only [h, norm_zero]; exact summable_zero) x
  simp only [h, zero_mul] at h1
  exact h1.unique hasSum_zero

/-- **Riemann-Lebesgue lemma.** The Fourier coefficients `fc f k` of a function `f : ℝ → ℂ` tend to
zero as `|k| → ∞`. No integrability is assumed: by convention the integral of a function which is
not integrable is zero. -/
theorem tendsto_fc (f : ℝ → ℂ) : Tendsto (fc f) cofinite (𝓝 0) := by
  have h1 := Real.tendsto_integral_exp_smul_cocompact (indicator (Ioc (0 : ℝ) 1) f)
  have h2 := h1.comp Int.tendsto_coe_cofinite
  refine h2.congr fun k ↦ ?_
  simp only [Function.comp_apply]
  rw [fc, intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  beta_reduce
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · rw [indicator_of_mem hx, indicator_of_mem hx, ex]
    congr 2
    push_cast
    ring
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
