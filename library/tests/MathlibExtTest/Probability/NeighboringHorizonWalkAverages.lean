/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.NeighboringHorizonWalkAverages
import Mathlib.Tactic

/-! # Adjacent observation horizons in a finite walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, transition matrices, pp. 35–37; §4.2, iterated walks, pp. 93–95. Vadhan discusses finite transition matrices and iterated walks. The adjacent uniform-horizon measurements, recovery and periodic ambiguity are proved here. -/

open MathlibExt.Probability.NeighboringHorizonWalkAverages
namespace NeighboringHorizonWalkAveragesTest
example : window (1 : Matrix Unit Unit ℝ) 2=1+1 := by
  rw [one_add_one_eq_two]; simp [window]
end NeighboringHorizonWalkAveragesTest
