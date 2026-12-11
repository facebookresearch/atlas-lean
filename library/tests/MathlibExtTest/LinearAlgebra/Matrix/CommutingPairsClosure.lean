/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.CommutingPairsClosure
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.CommutingPairsClosure

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private def sd : Set (Mat × Mat) := {p | ∃ (P : Matˣ) (d e : Fin 2 → ℂ),
  p.1 = P.val * diagonal d * (↑P⁻¹ : Mat) ∧ p.2 = P.val * diagonal e * (↑P⁻¹ : Mat)}
private def J : Mat := !![0, 1; 0, 0]

-- The closure is essential even for a pair of equal matrices. A nonzero square-zero Jordan
-- block cannot itself be similar to a diagonal matrix.
example : (J, J) ∈ closure sd ∧ (J, J) ∉ sd := by
  refine ⟨?_, ?_⟩
  · rw [sd, closure_simultaneouslyDiagonalizable_pairs]; exact Commute.refl _
  · rintro ⟨P,d,_,h,_⟩
    change J = P.val * diagonal d * (↑P⁻¹ : Mat) at h
    have square : J * J = 0 := by
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_succ]
    have d0 : diagonal d * diagonal d = 0 := by
      have e := congrArg (fun X : Mat ↦ (↑P⁻¹ : Mat) * X * P.val) square
      simpa [h, Matrix.mul_assoc] using e
    have hd (i) : d i = 0 := by
      have e := congrFun (congrFun d0 i) i
      simpa [diagonal_mul_diagonal, mul_self_eq_zero] using e
    have off := congrFun (congrFun h 0) 1
    have hd' : d = 0 := funext hd
    simp [hd', J] at off

-- A noncommuting pair is outside even the closure.
example : (J, Jᵀ) ∉ closure sd := by
  rw [sd, closure_simultaneouslyDiagonalizable_pairs]; intro h
  have eq := congrFun (congrFun (show Commute J Jᵀ from h).eq 0) 0
  simp [J, Matrix.mul_apply, Fin.sum_univ_succ] at eq

end MathlibExtTest.LinearAlgebra.Matrix.CommutingPairsClosure
