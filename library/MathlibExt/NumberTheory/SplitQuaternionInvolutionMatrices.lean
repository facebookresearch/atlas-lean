/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# An explicit split quaternion model over the rationals

## References

* A. Sutherland, *18.783 Elliptic Curves*, Fall 2025, Lecture 12, Example 12.16.
-/

namespace QuaternionAlgebra
open scoped Quaternion

private noncomputable def splitCoords : ℍ[ℚ,1,1] ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  AlgEquiv.ofCommutes {
    toFun q := !![q.re + q.imI, q.imJ + q.imK; q.imJ - q.imK, q.re - q.imI]
    invFun m := ⟨(m 0 0 + m 1 1)/2,(m 0 0-m 1 1)/2,(m 0 1+m 1 0)/2,(m 0 1-m 1 0)/2⟩
    left_inv q := by ext <;> dsimp <;> ring
    right_inv m := by ext i j; fin_cases i <;> fin_cases j <;> dsimp <;> ring
    map_add' q r := by ext i j; fin_cases i <;> fin_cases j <;> dsimp <;> ring
    map_mul' q r := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring } fun r => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [algebraMap_eq, Matrix.algebraMap_eq_diagonal]

/-- **Matrix coordinates of two anticommuting rational involutions.**
In the rational quaternion algebra with basis $1,i,j,ij$ and $i^2=j^2=1$, multiplication
corresponds to matrix multiplication under the displayed coordinate map. Its inverse recovers
the scalar and $i$ coordinates as the half-sum and half-difference of the diagonal entries,
and the $j$ and $ij$ coordinates likewise from the off-diagonal entries. The two nonzero
quaternions $1+i$ and $1-i$ have product zero.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 12](https://math.mit.edu/classes/18.783/2025/LectureNotes12.pdf), Fall 2025, Example 12.16, p. 5, gives the diagonal and swap matrices for the generators and the zero product. The entrywise formulas for the isomorphism and its inverse are derived here over the rationals. -/
public theorem split_quaternion_involution_matrix_coordinates :
    let i : ℍ[ℚ,1,1] := ⟨0,1,0,0⟩
    ∃ e : ℍ[ℚ,1,1] ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ,
      (∀ a b c d : ℚ, e ⟨a,b,c,d⟩ = !![a+b,c+d;c-d,a-b]) ∧
      (∀ m, e.symm m = ⟨(m 0 0+m 1 1)/2,(m 0 0-m 1 1)/2,(m 0 1+m 1 0)/2,(m 0 1-m 1 0)/2⟩) ∧
      1+i ≠ 0 ∧ 1-i ≠ 0 ∧ (1+i)*(1-i) = 0 := by
  refine ⟨splitCoords,fun _ _ _ _ => rfl,fun _ => rfl,?_,?_,?_⟩
  · intro h; have H := congrArg re h; norm_num at H
  · intro h; have H := congrArg re h; norm_num at H
  · ext <;> norm_num

end QuaternionAlgebra
