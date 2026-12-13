/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.GridPricedDistinguishingPivot
import Mathlib.Tactic

/-! # Grid-constrained tests for two advantages

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2, p. 169. Vadhan defines statistical difference by event advantages. The shared two-advantage criterion, integer tickets and sharp pivot rounding are derived here. -/

namespace GridPricedDistinguishingPivotTest
open MathlibExt.Probability.GridPricedDistinguishingPivot

example : score (fun _ : Unit ↦ 1) (fun _ ↦ 3) 2 1 (fun _ ↦ 4) 3=9 := by norm_num [score]

end GridPricedDistinguishingPivotTest
