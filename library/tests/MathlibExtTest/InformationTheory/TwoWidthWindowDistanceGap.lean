/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TwoWidthWindowDistanceGap
import Mathlib.Tactic

/-! # A gap in two-width window distances

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance. The joint two-width integer discrepancy spectrum is studied here. -/

namespace TwoWidthWindowDistanceGapTest
open MathlibExt.InformationTheory.TwoWidthWindowDistanceGap

example : let S : Finset ℤ := {0,1}; let f := fun i : ℤ ↦ if i∈S then (1:ℤ) else 0
    (marks S f 1).card + (marks S f 2).card = 6 := by decide

end TwoWidthWindowDistanceGapTest
