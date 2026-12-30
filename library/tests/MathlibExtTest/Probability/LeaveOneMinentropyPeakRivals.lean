/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LeaveOneMinentropyPeakRivals
import Mathlib.Tactic

/-! # Peak-mass inversion from single-label exclusions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, Definition 6.9, p. 173. Vadhan bounds individual atom probabilities to define min-entropy. These posterior peak measurements omit the identity of the maximizing atom. -/

namespace LeaveOneMinentropyPeakRivalsTest
open MathlibExt.Probability.LeaveOneMinentropyPeakRivals

example : let p : Fin 3 → ℝ := ![1/6, 1/3, 1/2]
    deck p 2 1 0 = 3/5 ∧ deck p 2 1 1 = 3/4 ∧ deck p 2 1 2 = 2/3 := by
  norm_num [deck]

end LeaveOneMinentropyPeakRivalsTest
