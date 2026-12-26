/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import MathlibExt.Analysis.PDE.KelvinTransform

/-!
# Tests for harmonic functions and inversion in the unit sphere

The examples apply the main results on `MetaMathlibExt.kelvinTransform` and compute the transform of
a linear function and the transform in the complex plane.
-/

open EuclideanGeometry InnerProductSpace Laplacian Module MetaMathlibExt
open scoped RealInnerProductSpace

namespace MathlibExtTest.Analysis.PDE.KelvinTransform

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

-- The Laplacian of the transform of a real-valued function, with the inversion written out.
example {f : E → ℝ} {x : E} (hx : x ≠ 0) (hf : ContDiffAt ℝ 2 f ((‖x‖ ^ 2)⁻¹ • x)) :
    Δ (kelvinTransform f) x =
      ‖x‖ ^ (-(finrank ℝ E : ℤ) - 2) * Δ f ((‖x‖ ^ 2)⁻¹ • x) := by
  rw [← inversion_zero_one_apply] at hf ⊢
  exact laplacian_kelvinTransform hf hx

-- Harmonicity on a set `U` that does not contain `0` is transported to the image of `U`. The set
-- need not be open.
example {f : E → F} {U : Set E} (h0 : (0 : E) ∉ U) (hf : HarmonicOnNhd f U) :
    HarmonicOnNhd (kelvinTransform f) (inversion 0 1 ⁻¹' U \ {0}) ∧
      HarmonicOnNhd (kelvinTransform f) (inversion 0 1 '' U) :=
  ⟨harmonicOnNhd_kelvinTransform hf, harmonicOnNhd_kelvinTransform_image hf h0⟩

-- The transform is an involution away from `0`.
example (f : E → F) : Set.EqOn (kelvinTransform (kelvinTransform f)) f {0}ᶜ :=
  fun _ hx ↦ kelvinTransform_kelvinTransform f hx

-- In dimension three, `x ↦ ‖x‖⁻¹` is harmonic away from `0`.
example : HarmonicOnNhd (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖⁻¹) {0}ᶜ := by
  simpa using harmonicOnNhd_norm_zpow_two_sub_finrank (E := EuclideanSpace ℝ (Fin 3))

-- The transform of the linear function `x ↦ ⟪a, x⟫` is `x ↦ ‖x‖ ^ (-n) * ⟪a, x⟫`.
omit [FiniteDimensional ℝ E] in
private lemma kelvinTransform_inner (a : E) {x : E} (hx : x ≠ 0) :
    kelvinTransform (fun y ↦ ⟪a, y⟫) x = ‖x‖ ^ (-(finrank ℝ E : ℤ)) * ⟪a, x⟫ := by
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [kelvinTransform_apply, inner_smul_right, smul_eq_mul, sub_eq_neg_add, zpow_add₀ h]
  field_simp

-- Hence `x ↦ ‖x‖ ^ (-n) * ⟪a, x⟫` is harmonic away from `0`.
example (a : E) : HarmonicOnNhd (fun x : E ↦ ‖x‖ ^ (-(finrank ℝ E : ℤ)) * ⟪a, x⟫) {0}ᶜ := by
  intro x hx
  have hlin (y : E) : HarmonicAt (fun z : E ↦ ⟪a, z⟫) y := by
    refine ⟨(innerSL ℝ a).contDiff.contDiffAt, .of_forall fun z ↦ ?_⟩
    have h1 : fderiv ℝ (fun z : E ↦ ⟪a, z⟫) = fun _ ↦ innerSL ℝ a := by
      ext1 w
      exact (innerSL ℝ a).fderiv
    simp [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_two_apply, h1]
  refine (harmonicAt_congr_nhds ?_).1 (harmonicAt_kelvinTransform (hlin _) hx)
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy using kelvinTransform_inner a hy

-- In the complex plane, the transform is the composition with `z ↦ 1 / conj z`.
example (f : ℂ → ℝ) (z : ℂ) : kelvinTransform f z = f (1 / starRingEnd ℂ z) := by
  rw [kelvinTransform_of_finrank_eq_two Complex.finrank_real_complex, Function.comp_apply,
    inversion_zero_one_apply]
  congr 1
  obtain rfl | hz := eq_or_ne z 0
  · simp
  · rw [Complex.sq_norm, Complex.real_smul, Complex.ofReal_inv, ← Complex.mul_conj]
    have : starRingEnd ℂ z ≠ 0 := by simpa using hz
    field_simp

#print axioms laplacian_kelvinTransform
#print axioms harmonicAt_kelvinTransform_iff
#print axioms harmonicOnNhd_kelvinTransform
#print axioms harmonicOnNhd_kelvinTransform_image
#print axioms kelvinTransform_kelvinTransform
#print axioms harmonicOnNhd_norm_zpow_two_sub_finrank

end MathlibExtTest.Analysis.PDE.KelvinTransform
