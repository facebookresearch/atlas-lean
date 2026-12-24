/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AdjacentPairSamplingOptimum
import Mathlib.Tactic

/-! # Adjacent pairs for a scalar sampling design

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance expansion, pp. 68–69. Vadhan samples to estimate an oracle average. This result chooses the pairing for a different design with one fair selection per pair and an exact quadratic objective. -/

open MathlibExt.Probability.AdjacentPairSamplingOptimum Finset
namespace AdjacentPairSamplingOptimumTest
-- Positions 0,1,2,3 have consecutive gaps 1,8,1. Adjacent pairs cost two,
-- whereas the crossing pairs (0,2),(1,3) have squared spans totalling 162.
private def g (i : ℕ) : ℝ := if i=1 then 8 else 1
example : (span g 0 1)^2+(span g 2 3)^2=2 ∧ (span g 0 2)^2+(span g 1 3)^2=162 := by
  norm_num [span,g,Finset.sum_Ico_succ_top,sum_range_succ]
end AdjacentPairSamplingOptimumTest
