/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QMultipleZetaValuesSzQMZVMulEqSumSzShuffle
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum

/-!
# Tests for the Schlesinger–Zudilin shuffle product

These examples check multiplicities, unequal positive weights, interior zeros,
and empty inputs, together with coefficients calculated from finite partial sums.

Reference: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Theorem 3 (Singer).
-/

open Finset PowerSeries MetaMathlibExt

namespace MathlibExtTest.NumberTheory.QMultipleZetaValuesSzQMZVMulEqSumSzShuffle

private lemma shuffle_one_one : szShuffle (szWord [1]) (szWord [1]) =
    [szWord [1, 1], szWord [1, 1], szWord [1, 0]] := by
  cbv

private lemma shuffle_two_one : szShuffle (szWord [2]) (szWord [1]) =
    [szWord [2, 1], szWord [2, 1], szWord [2, 0], szWord [1, 2], szWord [1, 1]] := by
  cbv

private lemma shuffle_zero_tail : szShuffle (szWord [1, 0]) (szWord [1]) =
    [szWord [1, 0, 1], szWord [1, 1, 0], szWord [1, 0, 0]] := by
  cbv

example : szQMZV [1] * szQMZV [1] =
    szQMZV [1, 1] + szQMZV [1, 1] + szQMZV [1, 0] := by
  rw [szQMZV_mul_eq_sum_szShuffle [1] [1] (by decide) (by decide), shuffle_one_one]
  simp [szQMZVWord, szWord, szIndexOfWordAux, add_assoc]

example : szQMZV [2] * szQMZV [1] =
    szQMZV [2, 1] + szQMZV [2, 1] + szQMZV [2, 0] + szQMZV [1, 2] + szQMZV [1, 1] := by
  rw [szQMZV_mul_eq_sum_szShuffle [2] [1] (by decide) (by decide), shuffle_two_one]
  simp [szQMZVWord, szWord, szIndexOfWordAux, add_assoc]

example : szQMZV [1, 0] * szQMZV [1] =
    szQMZV [1, 0, 1] + szQMZV [1, 1, 0] + szQMZV [1, 0, 0] := by
  rw [szQMZV_mul_eq_sum_szShuffle [1, 0] [1] (by decide) (by decide), shuffle_zero_tail]
  simp [szQMZVWord, szWord, szIndexOfWordAux, add_assoc]

example : szQMZV [] * szQMZV [1, 0] = szQMZV [1, 0] := by
  have h : szShuffle (szWord []) (szWord [1, 0]) = [szWord [1, 0]] := by cbv
  rw [szQMZV_mul_eq_sum_szShuffle [] [1, 0] (by simp) (by decide), h]
  simp [szWord, szQMZVWord, szIndexOfWordAux]

example : szQMZV [1, 0] * szQMZV [] = szQMZV [1, 0] := by
  have h : szShuffle (szWord [1, 0]) (szWord []) = [szWord [1, 0]] := by cbv
  rw [szQMZV_mul_eq_sum_szShuffle [1, 0] [] (by decide) (by simp), h]
  simp [szWord, szQMZVWord, szIndexOfWordAux]

example : coeff 2 (szQMZV [1] * szQMZV [1]) = 1 := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [sum_range_succ, coeff_zero_szQMZV_cons, coeff_one_szQMZV_singleton_one]

example : coeff 2 (szQMZV [1, 0]) = 1 := by
  rw [coeff_szQMZV_eq_coeff_partial]
  norm_num [szQMZVPartial, ← Ico_add_one_left_eq_Ioo, sum_Ico_eq_sum_range,
    sum_range_succ, mul_assoc, coeff_X_pow_mul', coeff_zero_eq_constantCoeff,
    constantCoeff_inv]

example : coeff 3 (szQMZV [1, 1]) = 1 ∧ coeff 3 (szQMZV [1, 0]) = 2 := by
  constructor
  all_goals
    rw [coeff_szQMZV_eq_coeff_partial]
    norm_num [szQMZVPartial, ← Ico_add_one_left_eq_Ioo, sum_Ico_eq_sum_range,
      sum_range_succ, mul_assoc, coeff_X_pow_mul', coeff_zero_eq_constantCoeff,
      constantCoeff_inv]
  · norm_num [coeff_one_mul, coeff_succ_X_mul, coeff_zero_eq_constantCoeff, constantCoeff_inv]
  · rw [PowerSeries.coeff_inv]
    norm_num [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]

end MathlibExtTest.NumberTheory.QMultipleZetaValuesSzQMZVMulEqSumSzShuffle
