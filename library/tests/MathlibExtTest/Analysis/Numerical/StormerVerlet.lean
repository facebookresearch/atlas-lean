/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.StormerVerlet
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Matrix

namespace MathlibExt.Analysis.Numerical

-- A nonconstant acceleration distinguishes the second kick from a kick at the old position.
example : stormerVerlet (fun q : ℝ ↦ -q) 1 (2, 0) = (1, -(3 / 2)) := by
  apply Prod.ext <;> norm_num [stormerVerlet, verletHalfVelocity, smul_eq_mul]

-- Joining those kicks produces a genuinely different incoming and outgoing half velocity.
example : staggeredLeapfrog (fun q : ℝ ↦ -q) 1 (1, -1) = (-1, -2) := by
  apply Prod.ext <;> norm_num [staggeredLeapfrog, smul_eq_mul]

example (f : ℝ → ℝ) (z : ℝ × ℝ) : stormerVerlet f 0 z = z := by
  simp [stormerVerlet, verletHalfVelocity]

-- The centered recurrence is checked with different consecutive positions.
example : let f := fun q : ℝ ↦ -q
    let z₀ : ℝ × ℝ := (2, 0)
    let z₁ := stormerVerlet f 1 z₀
    let z₂ := stormerVerlet f 1 z₁
    z₂.1 - (2 : ℝ) • z₁.1 + z₀.1 = -1 := by
  dsimp only
  rw [stormerVerlet_position_recurrence]
  norm_num [stormerVerlet, verletHalfVelocity, smul_eq_mul]

private noncomputable def mass : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![2]

-- A nonunit scalar mass makes the momentum and velocity different during the drift.
example : stormerVerletMomentum mass id 1 (![2], ![4]) = (![7 / 2], ![5 / 4]) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    norm_num [stormerVerletMomentum, mass, Matrix.inv_diagonal, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

-- The formal step has no drift with zero mass, even at nonzero momentum and step size.
example : stormerVerletMomentum (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 0) 2
    (![3], ![1]) = (![3], ![1]) := by
  have hM : ¬IsUnit (0 : Matrix (Fin 1) (Fin 1) ℝ).det := by
    rw [Matrix.det_fin_one]
    simp
  rw [stormerVerletMomentum_of_not_isUnit_det _ hM, smul_zero, sub_zero]

-- No velocity at this mass can represent the test's nonzero momentum.
example : ¬∃ v : Fin 1 → ℝ, (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v = ![1] := by
  rintro ⟨v, hv⟩
  rw [Matrix.zero_mulVec] at hv
  have h := congrFun hv (0 : Fin 1)
  norm_num at h

-- Use the change-of-variables theorem with a concrete nonidentity mass matrix.
example (q v : Fin 1 → ℝ) :
    let z := stormerVerlet (fun x ↦ -(mass⁻¹ *ᵥ x)) 1 (q, v)
    stormerVerletMomentum mass id 1 (q, mass *ᵥ v) = (z.1, mass *ᵥ z.2) := by
  apply stormerVerletMomentum_eq
  rw [Matrix.det_fin_one]
  norm_num [mass]

-- A negative step with no force still drifts and leaves the velocity unchanged.
example : stormerVerlet (fun _ : ℝ ↦ 0) (-2) (3, 5) = (-7, 5) := by
  apply Prod.ext <;> norm_num [stormerVerlet, verletHalfVelocity, smul_eq_mul]

end MathlibExt.Analysis.Numerical
