/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# An obstruction to integral similarity

## References

* K. Conrad, *Ideal classes and matrix conjugation over Z*, Example 3.7.
-/

namespace Matrix

/-- **Integral obstruction to transpose conjugacy.** For the matrix $A$ with rows $(1,-5)$ and
$(3,-1)$ no invertible integral matrix intertwines $A$ with its transpose. Over every field,
including the rationals and every prime residue field, such an invertible matrix exists.

Source: K. Conrad, [*Ideal classes and matrix conjugation over Z*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/matrixconj.pdf), Example 3.7, p. 14. The statement for every field is derived here from the two displayed intertwiners. -/
public theorem integral_transpose_obstruction :
    (let A : Matrix (Fin 2) (Fin 2) ℤ := !![1, -5; 3, -1]
     ¬ ∃ U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ, U.val * A = A.transpose * U.val) ∧
    ∀ (K : Type*) [Field K], let A : Matrix (Fin 2) (Fin 2) K := !![1, -5; 3, -1]
      ∃ U : (Matrix (Fin 2) (Fin 2) K)ˣ, U.val * A = A.transpose * U.val := by
  constructor
  · dsimp only; rintro ⟨U, he⟩
    let a := U.val 0 0; let b := U.val 0 1; let c := U.val 1 0; let d := U.val 1 1
    have h₀ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) he
    have h₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) he
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] at h₀ h₁
    change a*1+b*3 = 1*a+3*c at h₀
    change a*(-5)+b*(-1) = 1*b+3*d at h₁
    have hdet := Int.isUnit_iff.mp (isUnit_iff_isUnit_det U.val |>.mp U.isUnit)
    rw [Matrix.det_fin_two] at hdet
    change a*d-b*c=1 ∨ a*d-b*c = -1 at hdet
    have hc : c = b := by omega
    have eqn : -3*(a*d-b*c) = (a+b)^2 + 4*a^2 + 2*b^2 := by
      rw [hc]; linear_combination a*h₁
    have ha : a = 0 := by
      by_contra h
      have hsq : 1 ≤ a^2 := by have := sq_pos_of_ne_zero h; omega
      rcases hdet with h | h <;> rw [h] at eqn <;> nlinarith [sq_nonneg (a+b), sq_nonneg b]
    rw [ha] at h₁ hdet
    rw [hc] at hdet
    have hs : b^2 = 1 := by rcases hdet with h | h <;> nlinarith [sq_nonneg b]
    have hb : b = 1 ∨ b = -1 := by
      have := mul_eq_zero.mp (show (b-1)*(b+1)=0 by nlinarith)
      omega
    rcases hb with h | h <;> omega
  · intro K _
    let A : Matrix (Fin 2) (Fin 2) K := !![1, -5; 3, -1]
    change ∃ U : (Matrix (Fin 2) (Fin 2) K)ˣ, U.val * A = A.transpose * U.val
    by_cases h : (2 : K) = 0
    · let V : Matrix (Fin 2) (Fin 2) K := !![2, 1; 1, -4]
      have hv : V.det ≠ 0 := by
        rw [Matrix.det_fin_two]
        change 2*(-4)-1*1 ≠ (0 : K); rw [h]; simp
      obtain ⟨U, hU⟩ := (isUnit_iff_isUnit_det V).mpr (isUnit_iff_ne_zero.mpr hv)
      refine ⟨U, ?_⟩; rw [hU]; ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
      fin_cases i <;> fin_cases j <;> norm_num [V, A]
    · let V : Matrix (Fin 2) (Fin 2) K := !![1, -1; -1, -1]
      have hv : V.det ≠ 0 := by
        rw [Matrix.det_fin_two]
        change 1*(-1)-(-1)*(-1) ≠ (0 : K); convert neg_ne_zero.mpr h using 1; ring
      obtain ⟨U, hU⟩ := (isUnit_iff_isUnit_det V).mpr (isUnit_iff_ne_zero.mpr hv)
      refine ⟨U, ?_⟩; rw [hU]; ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
      fin_cases i <;> fin_cases j <;> norm_num [V, A]

end Matrix
