/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.CharZero
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

/-!
# `2 × 2` matrices commuting with their commutator commute

Over a field of characteristic zero, if `2 × 2` matrices `X`, `Y` both commute with `[X, Y] = XY - YX`,
then `X` and `Y` commute. (The commutator has trace zero, but that alone does not force it to vanish;
the two commutation hypotheses force its remaining entries to vanish in dimension two.)

## Main declarations

* `Matrix.commute_of_commute_commutator_fin_two`
-/

@[expose] public section

namespace Matrix

/-- For `2 × 2` matrices over a field of characteristic zero, if `X` and `Y` commute with
`X * Y - Y * X`, then `X * Y = Y * X`. -/
theorem commute_of_commute_commutator_fin_two {K : Type*} [Field K] [CharZero K]
    (X Y : Matrix (Fin 2) (Fin 2) K)
    (hXZ : X * (X * Y - Y * X) = (X * Y - Y * X) * X)
    (hYZ : Y * (X * Y - Y * X) = (X * Y - Y * X) * Y) :
    X * Y = Y * X := by
  have hXZ01 : (X * (X * Y - Y * X)) 0 1 = ((X * Y - Y * X) * X) 0 1 :=
    congr_fun (congr_fun hXZ 0) 1
  have hXZ10 : (X * (X * Y - Y * X)) 1 0 = ((X * Y - Y * X) * X) 1 0 :=
    congr_fun (congr_fun hXZ 1) 0
  have hYZ00 : (Y * (X * Y - Y * X)) 0 0 = ((X * Y - Y * X) * Y) 0 0 :=
    congr_fun (congr_fun hYZ 0) 0
  have hYZ01 : (Y * (X * Y - Y * X)) 0 1 = ((X * Y - Y * X) * Y) 0 1 :=
    congr_fun (congr_fun hYZ 0) 1
  have hYZ10 : (Y * (X * Y - Y * X)) 1 0 = ((X * Y - Y * X) * Y) 1 0 :=
    congr_fun (congr_fun hYZ 1) 0
  simp only [Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two, Fin.isValue] at hXZ01 hXZ10 hYZ00 hYZ01 hYZ10
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hZ00 : X 0 1 * Y 1 0 - Y 0 1 * X 1 0 = 0 := by
    have key : 2 * (X 0 1 * Y 1 0 - Y 0 1 * X 1 0) ^ 2 = 0 := by
      linear_combination (-Y 1 0) * hXZ01 + (-Y 0 1) * hXZ10 + (X 1 1 - X 0 0) * hYZ00
    exact pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp ((mul_eq_zero.mp key).resolve_left h2)
  have hZ01 : X 0 0 * Y 0 1 + X 0 1 * Y 1 1 - Y 0 0 * X 0 1 - Y 0 1 * X 1 1 = 0 := by
    have key : (X 0 0 * Y 0 1 + X 0 1 * Y 1 1 - Y 0 0 * X 0 1 - Y 0 1 * X 1 1) ^ 2 = 0 := by
      linear_combination Y 0 1 * hXZ01 + (-X 0 1) * hYZ01
    exact pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp key
  have hZ10 : X 1 0 * Y 0 0 + X 1 1 * Y 1 0 - Y 1 0 * X 0 0 - Y 1 1 * X 1 0 = 0 := by
    have key : (X 1 0 * Y 0 0 + X 1 1 * Y 1 0 - Y 1 0 * X 0 0 - Y 1 1 * X 1 0) ^ 2 = 0 := by
      linear_combination Y 1 0 * hXZ10 + (-X 1 0) * hYZ10
    exact pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp key
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]; linear_combination hZ00
  have h01 : (X * Y) 0 1 = (Y * X) 0 1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]; linear_combination hZ01
  have h10 : (X * Y) 1 0 = (Y * X) 1 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]; linear_combination hZ10
  have h11 : (X * Y) 1 1 = (Y * X) 1 1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]; linear_combination -hZ00
  funext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

end Matrix
