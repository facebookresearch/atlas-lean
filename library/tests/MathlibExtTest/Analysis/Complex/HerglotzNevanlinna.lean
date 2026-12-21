/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.HerglotzNevanlinna
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for Herglotz–Nevanlinna functions

* the identity, the constant `i` and `z ↦ -1/z` satisfy the definition;
* so does a function that agrees with the identity on the upper half-plane, whatever its other
  values;
* the pointwise form gives complex differentiability and a value in the upper half-plane at `i`;
* in the strict convention the constant `1` fails the definition, and so does `z ↦ -z`.
-/

namespace MathlibExtTest.Analysis.Complex.HerglotzNevanlinna

open MathlibExt.Analysis.Complex
open UpperHalfPlane (upperHalfPlaneSet)

-- The point `i` lies in the upper half-plane.
private theorem I_mem : Complex.I ∈ upperHalfPlaneSet := by
  show (0 : ℝ) < Complex.I.im
  simp

-- The identity satisfies the definition.
example : IsHerglotzNevanlinna id :=
  ⟨differentiableOn_id, fun _ hz ↦ hz⟩

-- So does the constant `i`.
example : IsHerglotzNevanlinna fun _ ↦ Complex.I :=
  ⟨differentiableOn_const _, fun _ _ ↦ I_mem⟩

-- So does the map `z ↦ -1/z`.
example : IsHerglotzNevanlinna fun z ↦ -z⁻¹ := by
  rw [isHerglotzNevanlinna_iff]
  intro z hz
  have him : 0 < z.im := hz
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at him
  refine ⟨(HasDerivAt.neg (hasDerivAt_inv hz0)).differentiableAt, ?_⟩
  have hpos : 0 < Complex.normSq z := Complex.normSq_pos.2 hz0
  simpa [Complex.inv_im, neg_div] using div_pos him hpos

-- Values off the upper half-plane play no role.
example : IsHerglotzNevanlinna fun z ↦ if 0 < z.im then z else 0 := by
  refine ⟨differentiableOn_id.congr fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have him : 0 < z.im := hz
    simp [him]
  · have him : 0 < z.im := hz
    simp [him]

-- The pointwise form at `i`, for the identity.
example : DifferentiableAt ℂ id Complex.I ∧ 0 < (id Complex.I).im :=
  (isHerglotzNevanlinna_iff id).1 ⟨differentiableOn_id, fun _ hz ↦ hz⟩ _ I_mem

-- In the strict convention a real constant fails the definition.
example : ¬ IsHerglotzNevanlinna fun _ ↦ 1 := by
  intro h
  have : (0 : ℝ) < (1 : ℂ).im := h.2 I_mem
  simp at this

-- The map `z ↦ -z` sends `i` to the lower half-plane.
example : ¬ IsHerglotzNevanlinna fun z ↦ -z := by
  intro h
  have : (0 : ℝ) < (-Complex.I).im := h.2 I_mem
  norm_num at this

end MathlibExtTest.Analysis.Complex.HerglotzNevanlinna
