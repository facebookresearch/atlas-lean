/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AntitheticSketchExactPairings
import Mathlib.Tactic

/-! # Exact antithetic pairings of a signed stream counter

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6, frequency moments of streams, pp. 75–76. Vadhan sketches frequency moments with signs. The multiplicity obstruction for a perfectly stable paired counter is derived here. -/

namespace AntitheticSketchExactPairingsTest
open MathlibExt.Probability.AntitheticSketchExactPairings
example : squared (fun i : Bool ↦ if i then 2 else 0) (fun _ ↦ false)=4 ∧
    squared (fun i : Bool ↦ if i then 2 else 0) (fun _ ↦ true)=4 := by
  norm_num [squared,Fintype.sum_bool]
end AntitheticSketchExactPairingsTest
