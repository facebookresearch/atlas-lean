/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.AlternatingQuadrisecant
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests for alternating visits to a line

Along a constant closed curve no affine subspace has alternating visits, and no affine subspace is
an alternating quadrisecant of a constant curve. A closed curve on the first coordinate axis, with
first coordinate $\operatorname{Re} w^2 + \operatorname{Re} w / 2 + \operatorname{Im} w / 2$ at
the point $w$ of the unit circle, has alternating visits to that axis.
-/

namespace MathlibExtTest.Geometry.AlternatingQuadrisecant

open MathlibExt.Geometry.AlternatingQuadrisecant

/-- Along a constant closed curve, no affine subspace has alternating visits. -/
theorem not_hasAlternatingVisits_const (p : EuclideanSpace ℝ (Fin 3))
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) :
    ¬ HasAlternatingVisits (ContinuousMap.const (AddCircle (1 : ℝ)) p) L := by
  rw [hasAlternatingVisits_iff]
  rintro ⟨-, a, b, c, d, -, -, -, -, hac, -, t₁, t₂, t₃, t₄, -, -, -, -, ha, hc, -, -⟩
  simp only [ContinuousMap.const_apply] at ha hc
  exact hac.left_ne_right (ha.symm.trans hc)

/-- No affine subspace is an alternating quadrisecant of a constant closed curve. -/
theorem not_isAlternatingQuadrisecant_const (p : EuclideanSpace ℝ (Fin 3))
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsAlternatingQuadrisecant (ContinuousMap.const (AddCircle (1 : ℝ)) p) L := by
  rw [isAlternatingQuadrisecant_iff]
  exact fun h => not_hasAlternatingVisits_const p L h.2

/-- The point `x • e₀` of the first coordinate axis. -/
private noncomputable def onAxis (x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  x • EuclideanSpace.single 0 1

/-- The first coordinate `Re w² + Re w / 2 + Im w / 2` of the curve, for `w` the point of the unit
circle at `z`. -/
private noncomputable def firstCoord (z : AddCircle (1 : ℝ)) : ℝ :=
  ((AddCircle.toCircle z : ℂ) ^ 2).re + (AddCircle.toCircle z : ℂ).re / 2 +
    (AddCircle.toCircle z : ℂ).im / 2

/-- The closed curve on the first coordinate axis with first coordinate `firstCoord`. -/
private noncomputable def wave : C(AddCircle (1 : ℝ), EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun z => onAxis (firstCoord z), by
    have hw : Continuous fun z : AddCircle (1 : ℝ) => (AddCircle.toCircle z : ℂ) :=
      continuous_subtype_val.comp AddCircle.continuous_toCircle
    unfold onAxis firstCoord
    fun_prop⟩

/-- The point of the unit circle at the image of `t`. -/
private theorem toCircle_coe (t : ℝ) :
    (AddCircle.toCircle (t : AddCircle (1 : ℝ)) : ℂ) =
      Complex.exp (↑(2 * Real.pi * t) * Complex.I) := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 2
  push_cast
  ring

/-- The values of `firstCoord` at `0`, `1/4`, `1/2` and `3/4`. -/
private theorem firstCoord_values :
    firstCoord ((0 : ℝ) : AddCircle (1 : ℝ)) = 3 / 2 ∧
      firstCoord ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) = -1 / 2 ∧
      firstCoord ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 1 / 2 ∧
      firstCoord ((3 / 4 : ℝ) : AddCircle (1 : ℝ)) = -3 / 2 := by
  have h0 : (AddCircle.toCircle ((0 : ℝ) : AddCircle (1 : ℝ)) : ℂ) = 1 := by
    rw [toCircle_coe]; simp
  have h1 : (AddCircle.toCircle ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) : ℂ) = Complex.I := by
    rw [toCircle_coe]
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast
    ring
  have h2 : (AddCircle.toCircle ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) : ℂ) = -1 := by
    rw [toCircle_coe]
    convert Complex.exp_pi_mul_I using 2
    push_cast
    ring
  have h3 : (AddCircle.toCircle ((3 / 4 : ℝ) : AddCircle (1 : ℝ)) : ℂ) = -Complex.I := by
    have : (↑(2 * Real.pi * (3 / 4)) : ℂ) * Complex.I =
        ↑Real.pi * Complex.I + ↑Real.pi / 2 * Complex.I := by push_cast; ring
    rw [toCircle_coe, this, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [firstCoord, h0, h1, h2, h3] <;> simp [sq] <;> norm_num

/-- `x • e₀` lies on the first coordinate axis. -/
private theorem onAxis_mem (x : ℝ) :
    onAxis x ∈ (ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))).toAffineSubspace :=
  Submodule.mem_toAffineSubspace.mpr (Submodule.smul_mem _ x (Submodule.mem_span_singleton_self _))

/-- `x • e₀ = y • e₀` only when `x = y`. -/
private theorem onAxis_injective : Function.Injective onAxis := by
  intro x y h
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  simpa [onAxis] using this

/-- The point `lineMap (x • e₀) (z • e₀) (1/2)` is the midpoint `((x + z) / 2) • e₀`. -/
private theorem onAxis_midpoint (x z : ℝ) :
    AffineMap.lineMap (onAxis x) (onAxis z) (1 / 2 : ℝ) = onAxis ((x + z) / 2) := by
  simp only [onAxis, AffineMap.lineMap_apply_module, smul_smul, ← add_smul]
  congr 1
  ring

example : HasAlternatingVisits wave
    (ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))).toAffineSubspace := by
  obtain ⟨v0, v1, v2, v3⟩ := firstCoord_values
  have hsbtw (x z : ℝ) (hxz : x ≠ z) : Sbtw ℝ (onAxis x) (onAxis ((x + z) / 2)) (onAxis z) := by
    rw [← onAxis_midpoint]
    exact sbtw_lineMap_iff.mpr ⟨onAxis_injective.ne hxz, by norm_num⟩
  rw [hasAlternatingVisits_iff, Submodule.toAffineSubspace_direction]
  refine ⟨finrank_span_singleton (by simp), onAxis (3 / 2), onAxis (1 / 2), onAxis (-1 / 2),
    onAxis (-3 / 2), onAxis_mem _, onAxis_mem _, onAxis_mem _, onAxis_mem _, ?_, ?_,
    0, 1 / 4, 1 / 2, 3 / 4, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · have := hsbtw (3 / 2) (-1 / 2) (by norm_num)
    norm_num at this ⊢
    exact this
  · have := hsbtw (1 / 2) (-3 / 2) (by norm_num)
    norm_num at this ⊢
    exact this
  · show onAxis (firstCoord _) = _
    rw [v0]
  · show onAxis (firstCoord _) = _
    rw [v1]
  · show onAxis (firstCoord _) = _
    rw [v2]
  · show onAxis (firstCoord _) = _
    rw [v3]

end MathlibExtTest.Geometry.AlternatingQuadrisecant
