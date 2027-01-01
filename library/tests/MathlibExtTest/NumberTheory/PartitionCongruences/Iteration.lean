/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.Iteration

/-!
# The first exponents and an untwisted step
-/

open MathlibExt.PartitionCongruences PowerSeries

example : exponent 7 1 = 1 ∧ exponent 7 2 = 2 ∧ exponent 7 3 = 2 ∧
    exponent 5 3 = 3 ∧ exponent 11 3 = 3 := by decide

example (n : ℕ) :
    coeff n (iterateSeries 7 2) = coeff (7 * n) (iterateSeries 7 1) := by
  change coeff n (transform 7 0 (iterateSeries 7 1)) = _
  rw [transform, pow_zero, one_mul, coeff_heckeU]
