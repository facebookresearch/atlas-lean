/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Approximation.ExtensionComplexityFaces
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for faces and projections of extended formulations

The unit interval in `ℚ^1` has an extended formulation with two inequalities. Its face `{1}`,
cut out by the valid inequality `x ≤ 1`, its slice by the equation `2x = 1`, and its image on the
diagonal of `ℚ^2` then have extension complexity at most `2`.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.ExtensionComplexity

open Matrix

-- The unit interval in `ℚ^1`.
private def unitInterval : Set (Fin 1 → ℚ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}

-- The inequalities are `-x ≤ 0` and `x ≤ 1`, with no extra variables and no equations.
private def unitIntervalFormulation : ExtendedFormulation unitInterval where
  auxDim := 0
  ineqRows := 2
  eqRows := 0
  ineqX := !![-1; 1]
  ineqY := 0
  ineqRhs := ![0, 1]
  eqX := 0
  eqY := 0
  eqRhs := 0
  mem_iff x := by
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨0, fun i => ?_, funext fun i => Fin.elim0 i⟩
      fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> linarith
    · rintro ⟨y, h, -⟩
      have h0 := h 0
      have h1 := h 1
      simp [Matrix.vecHead, Matrix.vecTail] at h0 h1
      exact ⟨by linarith, h1⟩

private theorem extensionComplexity_unitInterval_le : extensionComplexity unitInterval ≤ 2 :=
  extensionComplexity_le_iff.2 ⟨unitIntervalFormulation, le_rfl⟩

-- The face `{1}`, cut out by the valid inequality `x ≤ 1`.
example : extensionComplexity (unitInterval ∩ {x | ![1] ⬝ᵥ x = 1}) ≤ 2 := by
  have h := (extensionComplexity_inter_le_and_image_le unitInterval).2.2 ![1] 1
    (fun x hx => by simpa [dotProduct] using hx.2) (AffineMap.id ℚ (Fin 1 → ℚ))
  rw [AffineMap.coe_id, Set.image_id] at h
  exact h.trans extensionComplexity_unitInterval_le

-- The slice by the equation `2x = 1`, the point `1/2`.
example : extensionComplexity (unitInterval ∩ {x | !![2] *ᵥ x = ![1]}) ≤ 2 :=
  ((extensionComplexity_inter_le_and_image_le unitInterval).1 _ _).trans
    extensionComplexity_unitInterval_le

-- The image on the diagonal of `ℚ^2`, under the linear map `x ↦ (x, x)`.
example :
    extensionComplexity ((LinearMap.pi fun _ : Fin 2 =>
      LinearMap.proj (R := ℚ) (φ := fun _ : Fin 1 => ℚ) 0).toAffineMap '' unitInterval) ≤ 2 :=
  ((extensionComplexity_inter_le_and_image_le unitInterval).2.1 _).trans
    extensionComplexity_unitInterval_le

end Cslib.Algorithms.Lean.ExtensionComplexity
