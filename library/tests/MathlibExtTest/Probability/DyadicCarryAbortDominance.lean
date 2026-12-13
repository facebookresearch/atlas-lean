/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DyadicCarryAbortDominance
import Mathlib.Tactic

/-! # Single-carry dominance in dyadic odds products

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, pp. 22–23; Problem 2.2, p. 41. Vadhan discusses repeated random trials and fair choices. Here the odds factors compare separate versus carried binary weights in layer-abort accounting. -/

namespace DyadicCarryAbortDominanceTest
open MathlibExt.Probability.DyadicCarryAbortDominance

example : fee (1/2) = 9/5 ∧ fee (1/4) = 25/17 := by norm_num [fee]

end DyadicCarryAbortDominanceTest
