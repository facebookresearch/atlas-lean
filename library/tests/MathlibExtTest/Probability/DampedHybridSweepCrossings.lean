/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DampedHybridSweepCrossings
import Mathlib.Tactic

/-! # Damping-sensitive order of a hybrid sweep

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.3.1, hybrid argument, p. 226. Vadhan replaces successive samples to compare a test. We choose their order to minimize an accumulated weighted square cost. -/

namespace DampedHybridSweepCrossingsTest
open MathlibExt.Probability.DampedHybridSweepCrossings

example : let c := fun i : Bool ↦ if i then (2:ℝ) else 1
    let d := fun i : Bool ↦ if i then (2/3:ℝ) else 2
    cost c d (1/2) [false,true] < cost c d (1/2) [true,false] ∧
    cost c d 2 [true,false] < cost c d 2 [false,true] := by norm_num [cost]

end DampedHybridSweepCrossingsTest
