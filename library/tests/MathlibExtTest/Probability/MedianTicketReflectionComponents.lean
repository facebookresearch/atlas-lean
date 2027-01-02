/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MedianTicketReflectionComponents
import Mathlib.Tactic

/-! # Anonymous ordering from three-draw median tickets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetitions, pp. 22–23. Vadhan combines independent repetitions by a majority decision. At an ordered cutoff this is the median-of-three comparison used to assign named tickets here. -/

namespace MedianTicketReflectionComponentsTest
open MathlibExt.Probability.MedianTicketReflectionComponents

example : tickets 11 3 2 = tickets 11 3 6 ∧ tickets 11 3 2 ≠ tickets 11 3 5 := by
  norm_num [tickets]

end MedianTicketReflectionComponentsTest
