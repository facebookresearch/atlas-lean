/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.StickyTwoClassDivisorCrowding
import Mathlib.Tactic

/-! # Many alphabet sizes behind the same repeated-label runs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, p. 36. Vadhan introduces walks on a state space. The transition here copies the previous address or draws from a two-level stationary source. -/

namespace StickyTwoClassDivisorCrowdingTest
open MathlibExt.Probability.StickyTwoClassDivisorCrowding

example : trace 2 1 2 0 = 5/32 ∧ trace 2 1 0 (1/3) = 1 := by norm_num [trace]

end StickyTwoClassDivisorCrowdingTest
