/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PeakLoadRedrawLaw
import Mathlib.Tactic

/-! # One-key redraws and peak bucket load

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21, p. 64 and dictionary example, pp. 66–67. Vadhan bounds static collisions. This calculation conditions on an entire background table and concerns changes of its maximum, not counts of empty buckets. -/

open MathlibExt.Combinatorics.PeakLoadRedrawLaw
namespace PeakLoadRedrawLawTest
-- With background loads 1 and 3, only the address with load 3 can increase the
-- maximum. Rehashing from the other address to that one changes the peak by one.
private def l (i : Bool) := if i then 3 else 1
example : peak l false=3 ∧ peak l true=4 := by decide +kernel
end PeakLoadRedrawLawTest
