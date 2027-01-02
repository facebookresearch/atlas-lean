/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.ProductTwoInvolutions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Polynomial
namespace Matrix.GeneralLinearGroup

private abbrev G₂ := GeneralLinearGroup (Fin 2) (ZMod 2)
private def posA : G₂ where
  val := !![0, 1; 1, 1]
  inv := !![1, 1; 1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> decide
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> decide
private def swap : G₂ where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> decide
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> decide

-- The irreducible quadratic over F₂ is self-reciprocal. This example does not split
-- into eigenlines over the ground field; the conjugator and the two factors live over F₂.
example :
    ¬ posA.val.charpoly.Splits ∧ ∃ S T : G₂, S ^ 2 = 1 ∧ T ^ 2 = 1 ∧ posA = S * T := by
  constructor
  · intro hs
    obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero (degree_ne_of_natDegree_ne (by simp))
    rw [Matrix.charpoly_fin_two] at hx
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hx
    change x ^ 2 - Matrix.trace !![(0 : ZMod 2), 1; 1, 1] * x +
      Matrix.det !![(0 : ZMod 2), 1; 1, 1] = 0 at hx
    have hh : ∀ x : ZMod 2, x ^ 2 - Matrix.trace !![(0 : ZMod 2), 1; 1, 1] * x +
      Matrix.det !![(0 : ZMod 2), 1; 1, 1] ≠ 0 := by decide
    exact hh x hx
  · apply (exists_mul_involutions_iff_conjugate_inv posA).mpr
    use swap
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> decide

private abbrev G₃ := GeneralLinearGroup (Fin 3) ℚ
private def negA : G₃ where
  val := diagonal ![2, 2, 1/4]
  inv := diagonal ![1/2, 1/2, 4]
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; fin_cases i <;> norm_num
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; fin_cases i <;> norm_num

-- Determinant one does not suffice: this diagonal matrix and its inverse have different traces.
example :
    negA.val.det = 1 ∧ ¬ ∃ S T : G₃, S ^ 2 = 1 ∧ T ^ 2 = 1 ∧ negA = S * T := by
  constructor
  · norm_num [negA, det_diagonal, Fin.prod_univ_succ]
  · intro h
    obtain ⟨P, hP⟩ := (exists_mul_involutions_iff_conjugate_inv negA).mp h
    have ht := congrArg (fun U : G₃ => U.val.trace) hP
    change (P.val * negA.val * (P⁻¹).val).trace = (negA⁻¹).val.trace at ht
    rw [trace_units_conj] at ht
    change (diagonal ![(2 : ℚ), 2, 1/4]).trace = (diagonal ![(1/2 : ℚ), 1/2, 4]).trace at ht
    norm_num [trace, Fin.sum_univ_succ] at ht


private abbrev GL₂Q := GeneralLinearGroup (Fin 2) ℚ

private def reciprocalPair : GL₂Q where
  val := !![2, 0; 0, 1/2]
  inv := !![1/2, 0; 0, 2]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

private def reverser : GL₂Q where
  val := !![0, 2; 1, 0]
  inv := !![0, 1; 1/2, 0]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

-- The supplied conjugator need not be involutive: this one squares to twice the identity.
example : reverser ^ 2 ≠ 1 ∧ reverser * reciprocalPair * reverser⁻¹ = reciprocalPair⁻¹ ∧
    ∃ S T : GL₂Q, S ^ 2 = 1 ∧ T ^ 2 = 1 ∧ reciprocalPair = S * T := by
  have hr : reverser * reciprocalPair * reverser⁻¹ = reciprocalPair⁻¹ := by
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [reverser, reciprocalPair, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, hr, (exists_mul_involutions_iff_conjugate_inv reciprocalPair).mpr ⟨reverser, hr⟩⟩
  intro h
  have he := congrArg (fun U : GL₂Q => U.val 0 0) h
  norm_num [sq, reverser, Matrix.mul_apply, Fin.sum_univ_two] at he

end Matrix.GeneralLinearGroup
