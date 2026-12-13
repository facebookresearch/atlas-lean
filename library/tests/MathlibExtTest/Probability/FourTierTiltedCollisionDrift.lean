/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FourTierTiltedCollisionDrift
import Mathlib.Tactic

/-! # Hidden tiers of a tilted collision survey

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2, p. 180. Vadhan uses coincidence between independent copies to express collision probability. Here the copies are drawn under a controllable tilt shared by all atoms within a tier. -/

namespace FourTierTiltedCollisionDriftTest
open MathlibExt.Probability.FourTierTiltedCollisionDrift

example : three 1 1 1 1 1 1 = 1/3 ∧ three 1 2 1 1 4 1 = 3/8 := by norm_num [three]

end FourTierTiltedCollisionDriftTest
