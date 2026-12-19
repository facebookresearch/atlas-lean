/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquareRepresentationWindow
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt

open Finset PowerSeries

private theorem coeff_one_squareThetaSeries_pow (k : ℕ) :
    coeff 1 (squareThetaSeries ^ k) = (2 : ℤ) * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h0 : coeff 0 (squareThetaSeries ^ k) = 1 := by
      rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply,
        coeff_squareThetaSeries_small.1, one_pow]
    have hanti : antidiagonal (1 : ℕ) = ({(0, 1), (1, 0)} : Finset (ℕ × ℕ)) := by decide
    rw [pow_succ, coeff_mul, hanti]
    simp [h0, ih, coeff_squareThetaSeries_small.1, coeff_squareThetaSeries_small.2.1,
      mul_add, add_comm]

private theorem count_one_nat (k : ℕ) : sumOfSquaresRepCount k 1 = (2 : ℤ) * k := by
  simpa only [sumOfSquaresRepCount, zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
    using coeff_one_squareThetaSeries_pow k

-- With one represented unit, the three terms count the signed coordinate choices.
example : (∑ i ∈ range 3, sumOfSquaresRepCount ((3 : ℤ) - i) 1) = 12 := by
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
  change 0 + sumOfSquaresRepCount (3 : ℕ) 1 + sumOfSquaresRepCount (2 : ℕ) 1 +
    sumOfSquaresRepCount (1 : ℕ) 1 = 12
  rw [count_one_nat 3, count_one_nat 2, count_one_nat 1]
  norm_num

example : (5 : ℤ) ∣ ∑ i ∈ range 5, sumOfSquaresRepCount ((6 : ℤ) - i) 2 :=
  sum_sumOfSquaresRepCount_window (n := 2) (p := 5) (s := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide)

end MetaMathlibExt
