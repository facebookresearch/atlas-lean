/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TwoPatternAvoidanceCountsClassicalStatGF213231
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination

/-! # Tests for the ten statistics over permutations avoiding 213 and 231 -/

namespace MathlibExtTest.Combinatorics.Enumerative.TwoPatternAvoidanceCountsClassicalStatGF213231

open MetaMathlibExt MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted PowerSeries

-- The constant terms of the two sides show that the empty permutation contributes `1`.
private theorem constantCoeff_classicalStatGF :
    constantCoeff (classicalStatGF (pattern3 ![1, 0, 2]) (pattern3 ![1, 2, 0])) = 1 := by
  have h := congrArg constantCoeff classicalStatGF_213_231
  simp only [map_mul, map_sub, map_add, map_one, map_pow, constantCoeff_X, constantCoeff_C,
    mul_zero, zero_mul, sub_zero, zero_pow, one_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_sub, mul_one, zero_add, neg_mul, neg_neg] at h
  exact h

example :
    constantCoeff (classicalStatGF (pattern3 ![1, 0, 2]) (pattern3 ![1, 2, 0])) = 1 :=
  constantCoeff_classicalStatGF

-- The derivatives of the two sides at `0` show that the permutation of length one contributes
-- `u v s t`: its only entry is a left-to-right and a right-to-left maximum and minimum.
example : coeff 1 (classicalStatGF (pattern3 ![1, 0, 2]) (pattern3 ![1, 2, 0])) =
    MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 * MvPolynomial.X 5 := by
  have hc (f : PowerSeries (MvPolynomial (Fin 10) ℚ)) : constantCoeff (d⁄dX f) = coeff 1 f := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
    simp
  have h := congrArg (fun f => constantCoeff (d⁄dX f)) classicalStatGF_213_231
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, map_add, map_neg,
    Derivation.map_one_eq_zero, derivative_C, derivative_X, smul_eq_mul, nsmul_eq_mul,
    map_mul, map_one, map_pow, map_natCast, constantCoeff_X, constantCoeff_C,
    constantCoeff_classicalStatGF, hc, mul_zero, zero_mul, add_zero, zero_add, sub_zero,
    zero_sub, mul_one, one_mul, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    neg_zero] at h
  linear_combination h

end MathlibExtTest.Combinatorics.Enumerative.TwoPatternAvoidanceCountsClassicalStatGF213231
