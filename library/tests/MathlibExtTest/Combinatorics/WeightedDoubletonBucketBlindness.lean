/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WeightedDoubletonBucketBlindness
import Mathlib.Tactic

/-! # A blind load direction in weighted bucket readings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static hashing, p. 67. Vadhan describes storing keys by bucket. The weighted occupancy experiment and its invisible inventory changes are proved here. -/

namespace WeightedDoubletonBucketBlindnessTest
open MathlibExt.Combinatorics.WeightedDoubletonBucketBlindness
example : response (Polynomial.X^4+6*Polynomial.X^2+1) =
    response (4*Polynomial.X^3+4*Polynomial.X) := by
  have h := blind (0:Polynomial ℚ) 0 0 (by simp) (by simp) {0} (by simp)
  exact h.2.2.2.2
end WeightedDoubletonBucketBlindnessTest
