/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UniformSuccessRaceOrder
import Mathlib.Tactic

/-! # Winner probabilities with uniform tie breaking

The winner comparison and its bounds are derived here. Background on independent random trials: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, pp. 22–23; §2.3.1, p. 24. -/

open MathlibExt.Probability.UniformSuccessRaceOrder
namespace UniformSuccessRaceOrderTest
-- A third arm that always succeeds halves the winning-probability difference
-- between a sure-success arm and an always-failing arm.
example : win 1 0 [1]=1/2 ∧ win 0 1 [1]=0 := by norm_num [win,reward]
end UniformSuccessRaceOrderTest
