/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Local division by coordinates

A holomorphic function that vanishes at a point is, near that point, a combination with holomorphic
coefficients of the components of any holomorphic map with invertible derivative at the point, minus
their values there.
-/

public section

open Filter Metric Set
open scoped Topology

namespace MathlibExt.Analysis.Complex.SeveralVariables

/-- An analytic map differs from its value at a point by an analytic family of linear maps applied
to the displacement. -/
theorem exists_analyticAt_eq_add_apply {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] {f : E → F} {x₀ : E} (hf : AnalyticAt 𝕜 f x₀) :
    ∃ A : E → E →L[𝕜] F, AnalyticAt 𝕜 A x₀ ∧ ∀ᶠ y in 𝓝 x₀, f y = f x₀ + A y (y - x₀) := by
  obtain ⟨p, r, hp⟩ := hf
  have hrad : 0 < p.shift.radius := by
    rw [FormalMultilinearSeries.radius_shift]
    exact hp.r_pos.trans_le hp.r_le
  let A : E → E →L[𝕜] F := fun y ↦ p.shift.sum (y - x₀)
  have hA : HasFPowerSeriesOnBall A p.shift x₀ p.shift.radius := by
    simpa using (p.shift.hasFPowerSeriesOnBall hrad).comp_sub x₀
  have hshift : p.shift.unshift (f x₀) = p := by
    ext1 n
    rw [← hp.coeff_zero 0]
    cases n with
    | zero => exact (continuousMultilinearCurryFin0 𝕜 E F).symm_apply_apply (p 0)
    | succ n =>
      exact (continuousMultilinearCurryRightEquiv' 𝕜 n E F).symm_apply_apply (p (n + 1))
  have hA' := hA.unshift (z := f x₀)
  rw [hshift] at hA'
  refine ⟨A, hA.analyticAt, ?_⟩
  have hpos : 0 < min r p.shift.radius := lt_min hp.r_pos hrad
  filter_upwards [Metric.eball_mem_nhds x₀ hpos] with y hy
  exact (hp.mono hpos (min_le_left _ _)).unique (hA'.mono hpos (min_le_right _ _)) hy

/-- **Local division by coordinates.** Let `u : E → ℂ ^ ι` be analytic at `x₀` with bijective
derivative there. An analytic function `g` with `g x₀ = 0` is near `x₀` a combination of the
functions `u i - u i x₀` with analytic coefficients. -/
theorem exists_eq_sum_sub_mul {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [Fintype ι] {u : E → ι → ℂ} {x₀ : E} (hu : AnalyticAt ℂ u x₀)
    (hu' : Function.Bijective (fderiv ℂ u x₀)) {g : E → ℂ} (hg : AnalyticAt ℂ g x₀)
    (hg₀ : g x₀ = 0) :
    ∃ k : ι → E → ℂ, (∀ i, AnalyticAt ℂ (k i) x₀) ∧
      ∀ᶠ y in 𝓝 x₀, g y = ∑ i, (u y i - u x₀ i) * k i y := by
  classical
  obtain ⟨A, hA, hAu⟩ := exists_analyticAt_eq_add_apply hu
  obtain ⟨B, hB, hBg⟩ := exists_analyticAt_eq_add_apply hg
  -- The linear map `A x₀` is the derivative of `u`, so it is invertible.
  have hAx : fderiv ℂ u x₀ = A x₀ := by
    have h₁ : HasFDerivAt (fun y ↦ u x₀ + A y (y - x₀)) (A x₀) x₀ := by
      have h₂ := (hA.differentiableAt.hasFDerivAt.clm_apply
        ((hasFDerivAt_id (𝕜 := ℂ) x₀).sub_const x₀)).const_add (u x₀)
      refine h₂.congr_fderiv ?_
      ext w
      simp
    exact (h₁.congr_of_eventuallyEq hAu).fderiv
  let e : E ≃L[ℂ] (ι → ℂ) := ContinuousLinearEquiv.ofBijective (fderiv ℂ u x₀)
    (LinearMap.ker_eq_bot.2 hu'.1) (LinearMap.range_eq_top.2 hu'.2)
  let T : E → E →L[ℂ] E := fun y ↦ (e.symm : (ι → ℂ) →L[ℂ] E).comp (A y)
  have hT : AnalyticAt ℂ T x₀ :=
    ((ContinuousLinearMap.compL ℂ E (ι → ℂ) E (e.symm : (ι → ℂ) →L[ℂ] E)).analyticAt _).comp hA
  have hTx : T x₀ = 1 := by
    ext w
    change e.symm (A x₀ w) = w
    rw [← hAx]
    exact e.symm_apply_apply w
  have hunit : ∀ᶠ y in 𝓝 x₀, IsUnit (T y) :=
    hT.continuousAt.eventually_mem (Units.isOpen.mem_nhds (by rw [hTx]; exact isUnit_one))
  let R : E → E →L[ℂ] E := fun y ↦ Ring.inverse (T y)
  have hR : AnalyticAt ℂ R x₀ :=
    (analyticAt_inverse (𝕜 := ℂ) (1 : (E →L[ℂ] E)ˣ)).comp_of_eq hT hTx
  have hBR : AnalyticAt ℂ (fun y ↦ (B y).comp (R y)) x₀ :=
    AnalyticAt.comp_of_eq (f := fun y ↦ (B y, R y))
      ((ContinuousLinearMap.compL ℂ E E ℂ).analyticAt_bilinear (B x₀, R x₀)) (hB.prod hR) rfl
  refine ⟨fun i y ↦ B y (R y (e.symm (Pi.single i 1))), fun i ↦
    ((ContinuousLinearMap.apply ℂ ℂ (e.symm (Pi.single i 1))).analyticAt _).comp hBR, ?_⟩
  filter_upwards [hAu, hBg, hunit] with y h₁ h₂ h₃
  have h₄ : R y (e.symm (u y - u x₀)) = y - x₀ := by
    have h₅ : T y (y - x₀) = e.symm (u y - u x₀) := by
      rw [h₁, add_sub_cancel_left]
      rfl
    rw [← h₅]
    exact congr($(Ring.inverse_mul_cancel _ h₃) (y - x₀))
  have h₅ : u y - u x₀ = ∑ i, (u y i - u x₀ i) • (Pi.single i 1 : ι → ℂ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h₂, hg₀, zero_add, ← h₄, h₅]
  simp only [map_sum, map_smul, smul_eq_mul]

end MathlibExt.Analysis.Complex.SeveralVariables
