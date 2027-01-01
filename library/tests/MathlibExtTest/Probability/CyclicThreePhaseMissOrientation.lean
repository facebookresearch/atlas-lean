/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CyclicThreePhaseMissOrientation
import Mathlib.Tactic

/-! # Recovering orientation in a periodic repetition schedule

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.2, one-sided independent repetition, p. 19; §3.5.4, repeated tests, pp. 68–69. Vadhan uses repeated tests to reduce error. The cyclic three-rate readout and its orientation-identifying probe are derived here. -/

namespace CyclicThreePhaseMissOrientationTest
open MathlibExt.Probability.CyclicThreePhaseMissOrientation
example : readings (1/4) (1/2) (3/4)≠readings (3/4) (1/2) (1/4) := by
  norm_num [readings]
end CyclicThreePhaseMissOrientationTest
