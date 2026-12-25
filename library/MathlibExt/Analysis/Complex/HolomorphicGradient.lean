/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import MathlibExt.Analysis.Calculus.Gradient

/-!
# Gradients of real functions on the plane and holomorphic maps

The gradient `∇ f z` of a function `f : ℂ → ℝ`, for the real inner product
`⟪a, b⟫ = Re (conj a * b)`, is a complex number. This file describes how it interacts with
holomorphic functions.

## Main results

* `Complex.gradient_comp_of_hasDerivAt`: the chain rule `∇ (f ∘ τ) z = conj τ'(z) * ∇ f (τ z)`
  for a holomorphic map `τ`, a case of `MetaMathlibExt.gradient_comp`.
* `Complex.setIntegral_image_inner`: the change of variables formula for the integral of
  `⟪a, b⟫` under an injective holomorphic map. With the chain rule it gives the conformal
  invariance of the Dirichlet integral `∫ ⟪∇ f, ∇ g⟫`.
* `Complex.hasGradientAt_re`, `Complex.hasGradientAt_im`: the gradients of the real and the
  imaginary part of a holomorphic function.
* `Complex.integral_inner_I_mul_gradient_eq_zero`: a gradient turned by a right angle is
  orthogonal to the gradients of test functions.
-/

public section

open Set Filter Topology MeasureTheory
open scoped ComplexConjugate Gradient

namespace Complex

/-- **Chain rule for the gradient and a holomorphic map.** Let `f : ℂ → ℝ` be real differentiable at
`τ z` and let `τ : ℂ → ℂ` have complex derivative `τ'` at `z`. Then the gradient of `f ∘ τ` at `z`
is the product of the complex conjugate of `τ'` and the gradient of `f` at `τ z`. -/
theorem gradient_comp_of_hasDerivAt {f : ℂ → ℝ} {τ : ℂ → ℂ} {τ' z : ℂ}
    (hf : DifferentiableAt ℝ f (τ z)) (hτ : HasDerivAt τ τ' z) :
    ∇ (f ∘ τ) z = conj τ' * ∇ f (τ z) := by
  have h1 : HasFDerivAt τ ((ContinuousLinearMap.toSpanSingleton ℂ τ').restrictScalars ℝ) z :=
    hτ.hasFDerivAt.restrictScalars ℝ
  rw [MetaMathlibExt.gradient_comp hf h1.differentiableAt, h1.fderiv]
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [Complex.inner, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, map_mul, conj_conj]
  ring_nf

/-- **Gradient of the real part of a complex differentiable function.** If `s : ℂ → ℂ` has complex
derivative `s'` at `z`, then the gradient of the real part of `s` at `z` is the complex conjugate of
`s'`. -/
theorem hasGradientAt_re {s : ℂ → ℂ} {s' z : ℂ} (hs : HasDerivAt s s' z) :
    HasGradientAt (fun w ↦ (s w).re) (conj s') z := by
  have h1 : HasFDerivAt s ((ContinuousLinearMap.toSpanSingleton ℂ s').restrictScalars ℝ) z :=
    hs.hasFDerivAt.restrictScalars ℝ
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (reCLM.hasFDerivAt.comp z h1).congr_fderiv ?_
  ext v
  simp [Complex.inner]

/-- **Gradient of the imaginary part of a complex differentiable function.** If `s : ℂ → ℂ` has
complex derivative `s'` at `z`, then the gradient of the imaginary part of `s` at `z` is `i` times
the complex conjugate of `s'`. -/
theorem hasGradientAt_im {s : ℂ → ℂ} {s' z : ℂ} (hs : HasDerivAt s s' z) :
    HasGradientAt (fun w ↦ (s w).im) (I * conj s') z := by
  have h1 : HasFDerivAt s ((ContinuousLinearMap.toSpanSingleton ℂ s').restrictScalars ℝ) z :=
    hs.hasFDerivAt.restrictScalars ℝ
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (imCLM.hasFDerivAt.comp z h1).congr_fderiv ?_
  ext v
  simp [Complex.inner]
  ring

/-- **Change of variables for the inner product of two vector fields.** Let `τ : ℂ → ℂ` be injective
on a measurable set `s ⊆ ℂ`, with complex derivative `τ' z` at every `z ∈ s`. For all functions
`a, b : ℂ → ℂ`, the integral of `⟪a, b⟫` over `τ '' s` equals the integral over `s` of
`⟪conj τ' * a ∘ τ, conj τ' * b ∘ τ⟫`. Here `⟪a, b⟫ = Re (conj a * b)`, and the integral of a
function that is not integrable is `0`. -/
theorem setIntegral_image_inner {s : Set ℂ} (hs : MeasurableSet s) {τ τ' : ℂ → ℂ}
    (hτ : ∀ z ∈ s, HasDerivAt τ (τ' z) z) (hinj : InjOn τ s) (a b : ℂ → ℂ) :
    ∫ w in τ '' s, inner ℝ (a w) (b w) =
      ∫ z in s, inner ℝ (conj (τ' z) * a (τ z)) (conj (τ' z) * b (τ z)) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (f' := fun z ↦ (ContinuousLinearMap.toSpanSingleton ℂ (τ' z)).restrictScalars ℝ)
    (fun z hz ↦ ((hτ z hz).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) hinj]
  refine setIntegral_congr_fun hs fun z _ ↦ ?_
  have hdet : ((ContinuousLinearMap.toSpanSingleton ℂ (τ' z)).restrictScalars ℝ).det =
      normSq (τ' z) := by
    have : (((ContinuousLinearMap.toSpanSingleton ℂ (τ' z)).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
        ℂ →ₗ[ℝ] ℂ) = ((LinearMap.mulLeft ℂ (τ' z)).restrictScalars ℝ) := by
      ext
      simp [mul_comm]
    rw [ContinuousLinearMap.det, this, LinearMap.det_restrictScalars, LinearMap.det_mulLeft,
      Algebra.norm_complex_apply]
  rw [hdet, abs_of_nonneg (normSq_nonneg _)]
  simp only [smul_eq_mul, Complex.inner, map_mul, conj_conj, normSq_apply]
  simp
  ring

/-- **A rotated gradient is orthogonal to the gradients of test functions.** Let `U ⊆ ℂ` be open,
let `a : ℂ → ℝ` be continuously differentiable on `U`, and let `b : ℂ → ℝ` be twice continuously
differentiable with compact support contained in `U`. Then the integral over the plane of
`⟪i ∇ a, ∇ b⟫` is `0`, where `⟪v, w⟫ = Re (conj v * w)`. -/
theorem integral_inner_I_mul_gradient_eq_zero {a b : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (ha : ContDiffOn ℝ 1 a U) (hb : ContDiff ℝ 2 b) (hbc : HasCompactSupport b)
    (hbU : tsupport b ⊆ U) :
    ∫ z, inner ℝ (I * ∇ a z) (∇ b z) = 0 := by
  have hb1 : ContDiff ℝ 1 (fderiv ℝ b) := hb.fderiv_right (by norm_num)
  have hbv : ∀ v : ℂ, ContDiff ℝ 1 fun z ↦ fderiv ℝ b z v := fun v ↦ hb1.clm_apply contDiff_const
  have hts : ∀ v : ℂ, tsupport (fun z ↦ fderiv ℝ b z v) ⊆ U := fun v ↦
    (tsupport_fderiv_apply_subset ℝ v).trans hbU
  have hcs : ∀ v : ℂ, HasCompactSupport (fun z ↦ fderiv ℝ b z v) := fun v ↦ hbc.fderiv_apply ℝ v
  have hac : ∀ v : ℂ, ContinuousOn (fun z ↦ fderiv ℝ a z v) U := fun v ↦
    (ha.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  -- a product with one factor supported in `U` is integrable
  have hprod : ∀ f g : ℂ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
      ContinuousOn g U → Integrable fun z ↦ f z * g z := by
    intro f g hf hfc hfU hg
    refine Continuous.integrable_of_hasCompactSupport (continuous_of_tsupport fun z hz ↦ ?_)
      hfc.mul_right
    exact hf.continuousAt.mul
      (hg.continuousAt (hU.mem_nhds (hfU (tsupport_mul_subset_left hz))))
  have hint : ∀ v w : ℂ, Integrable fun z ↦ fderiv ℝ b z v * fderiv ℝ a z w := fun v w ↦
    hprod _ _ (hbv v).continuous (hcs v) (hts v) (hac w)
  have parts : ∀ v w : ℂ, ∫ z, fderiv ℝ b z v * fderiv ℝ a z w =
      - ∫ z, fderiv ℝ (fun y ↦ fderiv ℝ b y v) z w * a z := by
    intro v w
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ (hint v w)
      (hprod _ _ (hbv v).continuous (hcs v) (hts v) ha.continuousOn)
      (fun z _ ↦ (hbv v).differentiable (by norm_num) z)
      (fun z hz ↦ (ha.contDiffAt (hU.mem_nhds (hts v hz))).differentiableAt (by norm_num))
    exact hprod _ _ (((hbv v).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      ((hcs v).fderiv_apply ℝ w) ((tsupport_fderiv_apply_subset ℝ w).trans (hts v))
      ha.continuousOn
  have hsymm : ∀ z, fderiv ℝ (fun y ↦ fderiv ℝ b y 1) z I =
      fderiv ℝ (fun y ↦ fderiv ℝ b y I) z 1 := by
    intro z
    have hd : DifferentiableAt ℝ (fderiv ℝ b) z := hb1.differentiable (by norm_num) z
    have hs := (hb.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
    rw [fderiv_clm_apply hd (differentiableAt_const _),
      fderiv_clm_apply hd (differentiableAt_const _)]
    simpa using hs I 1
  have hpt : ∀ z, inner ℝ (I * ∇ a z) (∇ b z) =
      fderiv ℝ b z I * fderiv ℝ a z 1 - fderiv ℝ b z 1 * fderiv ℝ a z I := by
    intro z
    have h1 : fderiv ℝ a z 1 = (∇ a z).re := by
      rw [← inner_gradient_left (𝕜 := ℝ), Complex.inner]; simp
    have h2 : fderiv ℝ a z I = (∇ a z).im := by
      rw [← inner_gradient_left (𝕜 := ℝ), Complex.inner]; simp
    have h3 : I * ∇ a z = (-(∇ a z).im) • (1 : ℂ) + (∇ a z).re • I := by
      apply Complex.ext <;> simp
    rw [inner_gradient_right, h3, map_add, map_smul, map_smul, h1, h2]
    simp
    ring
  simp_rw [hpt]
  rw [integral_sub (hint _ _) (hint _ _), parts, parts]
  simp_rw [hsymm]
  ring

end Complex
