/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeometricSumsTwoSquaresCyclotomic

open Polynomial
open MathlibExt.NumberTheory.GeometricSumsTwoSquaresWanted

example : phi4pX1 3 = (X : ℤ[X]) ^ 2 - 1 := by
  norm_num [phi4pX1, Finset.sum_range_succ, smul_eq_C_mul]
  ring

example : phi4pY1 3 = (X : ℤ[X]) := by
  norm_num [phi4pY1, Finset.sum_range_succ, smul_eq_C_mul]

-- The smallest odd prime checks both end signs and the indexing of the explicit sums.
example : Polynomial.cyclotomic 12 ℤ = X ^ 4 - X ^ 2 + 1 := by
  rw [show 12 = 4 * 3 by rfl, cyclotomicFourMul_eq_sq_add_sq 3 (by decide) (by decide)]
  norm_num [phi4pX1, phi4pY1, Finset.sum_range_succ, smul_eq_C_mul]
  ring

-- A nontrivial prime power distinguishes substitution by p^(k-1) from p^k.
example : Polynomial.cyclotomic 36 ℤ = X ^ 12 - X ^ 6 + 1 := by
  rw [show 36 = 4 * 3 ^ 2 by rfl,
    cyclotomicFourMulPow_eq_sq_add_sq 3 2 (by decide) (by decide) (by decide)]
  norm_num [phi4pX1, phi4pY1, Finset.sum_range_succ, smul_eq_C_mul, pow_comp]
  ring

#print axioms cyclotomicFourMul_eq_sq_add_sq
#print axioms cyclotomicFourMulPow_eq_sq_add_sq
