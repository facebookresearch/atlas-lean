/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CalibratedPrefixPotentialSlices
import Mathlib.Tactic

/-! # Depth and item calibration on revealed subsets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.4, conditional expectations under prefix decisions, pp. 59–60. Vadhan updates a conditional score as decisions are fixed. The two depth-dependent distortions of its increments and their slice obstruction are derived here. -/

namespace CalibratedPrefixPotentialSlicesTest
open MathlibExt.Combinatorics.CalibratedPrefixPotentialSlices

example : increment (fun A : Finset Bool ↦ (A.card : ℝ)^2) (fun _ ↦ 2) (fun _ ↦ 3)
    (fun _ ↦ 1) {true} false = 9 := by norm_num [increment]

end CalibratedPrefixPotentialSlicesTest
