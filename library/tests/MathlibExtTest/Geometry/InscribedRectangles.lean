/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.InscribedRectangles
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the aspect-ratio parameters of inscribed rectangles -/

namespace MathlibExtTest.Geometry.InscribedRectangles

open Manifold Real MeasureTheory
open scoped ContDiff
open MathlibExt.Geometry.InscribedRectanglesWanted.InscribedRectangles

/-- The bound applies to the original smooth embedding predicate, with no extra hypothesis. -/
example (γ : Circle → ℝ × ℝ) (hγ : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℝ × ℝ) ∞ γ) :
    volume (X γ) ≥ 1 / 3 := theorem_1 γ hγ

/-- A constant parametrization cannot contain an inscribed rectangle, even at parameter zero. -/
example (p : ℝ × ℝ) : X (fun _ ↦ p) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨_,a,b,θ,_,hi,h⟩
  have he (i : Fin 4) : rectangleCorners a b θ i = p := by
    obtain ⟨_,e⟩ := h i
    exact e.symm
  exact (zero_ne_one : (0 : Fin 4) ≠ 1) (hi ((he 0).trans (he 1).symm))

/-- Parameter one is attained by a square on the circle of radius `√2`. -/
example : 1 ∈ X (fun z ↦ ((z : ℂ).re - (z : ℂ).im, (z : ℂ).re + (z : ℂ).im)) := by
  refine ⟨⟨zero_le_one, le_rfl⟩, (1,1), (-1,-1), 0, ?_, ?_, ?_⟩
  · norm_num [aspectRatio, Real.tan_pi_div_four]
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [rectangleCorners,
      axisAlignedRectangleCorners, ContinuousLinearMap.rotation_apply] at h
  · let u : Circle := Circle.exp (π / 2)
    have e : (u : ℂ) = Complex.I := by
      rw [show u = Circle.exp (π/2) from rfl, Circle.coe_exp, Complex.ofReal_div,
        Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
    intro i
    fin_cases i
    · exact ⟨1, by norm_num [rectangleCorners, axisAlignedRectangleCorners,
        ContinuousLinearMap.rotation_apply]⟩
    · exact ⟨u, by norm_num [e, rectangleCorners, axisAlignedRectangleCorners,
        ContinuousLinearMap.rotation_apply]⟩
    · exact ⟨-1, by norm_num [rectangleCorners, axisAlignedRectangleCorners,
        ContinuousLinearMap.rotation_apply]⟩
    · exact ⟨-u, by norm_num [e, rectangleCorners, axisAlignedRectangleCorners,
        ContinuousLinearMap.rotation_apply]⟩

end MathlibExtTest.Geometry.InscribedRectangles
