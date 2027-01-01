/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AscendingNaplesGeneratingFunction

/-! # Coefficients of the generating functions for ascending Naples parking functions -/

open MetaMathlibExt PowerSeries

-- Below the shift degree there is no convolution term: U_{n,k} = U_{n,k-1} for n < k.
example {n k : ℕ} (hn : n < k) :
    ascendingNaplesOneCount n k = ascendingNaplesOneCount n (k - 1) := by
  have h := congrArg (coeff n) (ascendingNaples_generatingFunction (k := k) (by omega)).2
  simpa only [coeff_mk, map_add, mul_assoc, coeff_natCast_mul, coeff_X_pow_mul',
    ite_eq_right (not_le.mpr hn), mul_zero, add_zero] using h

-- The same holds for the unrestricted count: I_{n,k} = I_{n,k-1} for n < k.
example {n k : ℕ} (hn : n < k) :
    ascendingNaplesCount n k = ascendingNaplesCount n (k - 1) := by
  have h := congrArg (coeff n) (ascendingNaples_generatingFunction (k := k) (by omega)).1
  simpa only [coeff_mk, map_add, mul_assoc, coeff_natCast_mul, coeff_X_pow_mul',
    ite_eq_right (not_le.mpr hn), mul_zero, add_zero] using h

-- The coefficient of x^2 in the first identity at k = 1:
-- I_{2,1} = I_{2,0} + C_1 (I_{0,0} U_{1,1} + I_{1,0} U_{0,1}) = 2 + (1 + 0) = 3.
example : ascendingNaplesCount 2 1 = 3 := by
  have h := congrArg (coeff 2) (ascendingNaples_generatingFunction (k := 1) le_rfl).1
  rw [coeff_mk, map_add, coeff_mk, mul_assoc, mul_assoc, coeff_natCast_mul, coeff_X_pow_mul',
    ite_eq_left (by norm_num), coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [coeff_mk, Finset.sum_range_succ, Finset.sum_range_zero, catalan_one,
    Nat.cast_id, one_mul, zero_add] at h
  rw [h]
  decide

-- The coefficient of x^2 in the second identity at k = 1:
-- U_{2,1} = U_{2,0} + C_1 (U_{0,0} U_{1,1} + U_{1,0} U_{0,1}) = 2 + (0 + 0) = 2.
example : ascendingNaplesOneCount 2 1 = 2 := by
  have h := congrArg (coeff 2) (ascendingNaples_generatingFunction (k := 1) le_rfl).2
  rw [coeff_mk, map_add, coeff_mk, mul_assoc, mul_assoc, coeff_natCast_mul, coeff_X_pow_mul',
    ite_eq_left (by norm_num), coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [coeff_mk, Finset.sum_range_succ, Finset.sum_range_zero, catalan_one,
    Nat.cast_id, one_mul, zero_add] at h
  rw [h]
  decide
