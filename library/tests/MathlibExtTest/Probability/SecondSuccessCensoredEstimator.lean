/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SecondSuccessCensoredEstimator
import Mathlib.Tactic

/-! # Mean estimation at a censored second success

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance, pp. 68–69. Vadhan samples an oracle a fixed number of times. The stopped and censored experiment here uses a different estimator and an exact finite-horizon risk calculation. -/

open MathlibExt.Probability.SecondSuccessCensoredEstimator Finset
namespace SecondSuccessCensoredEstimatorTest
-- For two fair tosses the capped estimator is 1, 1/2 or 0. The single-success class
-- has mass 1/2, so the second moment is 3/8 and the mean remains 1/2.
example : moment (1/2) 1 1=1/2 ∧ moment (1/2) 1 2=3/8 := by
  norm_num [moment,live,sum_range_succ]
end SecondSuccessCensoredEstimatorTest
