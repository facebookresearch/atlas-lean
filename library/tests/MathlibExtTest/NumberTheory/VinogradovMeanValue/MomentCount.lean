/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.VinogradovMeanValue.MomentCount

open MathlibExt.NumberTheory.VinogradovMeanValueWanted.NumberTheory.VinogradovMeanValue

-- There is one pair of empty tuples even over an empty interval.
example (k X : ℕ) : J 0 k X = 1 := by
  simp [J]

-- At degree zero the equality of sums of zeroth powers imposes no restriction.
example (s X : ℕ) : J s 0 X = (X : ℝ) ^ (2 * s) := by
  simp [J, Nat.card_Icc, two_mul, pow_add]

-- On {1, 2}, sums of two entries have multiplicities 1, 2, 1.
example : J 2 1 2 = 6 := by
  unfold J
  norm_cast
