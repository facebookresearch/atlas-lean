/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LateEvenTwoModeClock
import Mathlib.Tactic

/-! # Idle tickets in a two-mode walk clock

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.3, p. 40. Vadhan describes contraction using walk eigenmodes. The clock here is designed to annihilate two specified modes rather than bound all modes by one gap. -/

namespace LateEvenTwoModeClockTest
open MathlibExt.Probability.LateEvenTwoModeClock

example : idle (1/2) 0 = 1/15 ∧ idle 1 1 = 3/8 := by
  norm_num [idle, Finset.sum_range_succ]

end LateEvenTwoModeClockTest
