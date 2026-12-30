/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA179524WeightedSumDivisibilityHolds

/-!
# Concrete checks for weighted binomial sums

These examples cover negative sequence values, cancellation between nonzero
binomial terms, and both odd and even positive lengths.
-/

open MathlibExt.NumberTheory.OeisA179524Wanted

example : a 2 = -15 := by
  norm_num [a, Finset.sum_range_succ, Nat.choose]

example : a 4 = 1 := by
  norm_num [a, Finset.sum_range_succ, Nat.choose]

example : (3 : ℤ) ∣ ∑ k ∈ Finset.range 3, (20 * (k : ℤ) + 17) * a k := by
  norm_num [a, Finset.sum_range_succ, Nat.choose]

example : (5 : ℤ) ∣ ∑ k ∈ Finset.range 5, (20 * (k : ℤ) + 17) * a k := by
  norm_num [a, Finset.sum_range_succ, Nat.choose]

example : (8 : ℤ) ∣ ∑ k ∈ Finset.range 8, (20 * (k : ℤ) + 17) * a k := by
  norm_num [a, Finset.sum_range_succ, Nat.choose]
