/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.StaleClockSilentWalkModes
import Mathlib.Tactic

/-! # Silent modes in independent stale-time readouts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transitions, p. 36. Vadhan studies powers of a transition operator. Independently stale timestamps on both ends and the spectral inverse are introduced here. -/

namespace StaleClockSilentWalkModesTest
open MathlibExt.Probability.StaleClockSilentWalkModes

example : lag (1/4) (-1/3) 1=0 ∧ lag (1/4) (-1/2) 1≠0 := by norm_num [lag]

end StaleClockSilentWalkModesTest
