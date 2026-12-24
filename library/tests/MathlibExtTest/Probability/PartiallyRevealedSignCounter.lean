/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PartiallyRevealedSignCounter
import Mathlib.Tactic

/-! # Partial sign information in squared frequency counters

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6, pp. 75–76. Vadhan asks for the moments of a signed stream counter. The partial-sign prediction problem for independent fair signs is proved here. -/

open MathlibExt.Probability.PartiallyRevealedSignCounter
namespace PartiallyRevealedSignCounterTest
-- Opposite signs cancel for two unit frequencies, whereas agreeing signs give squared sum four.
example : counter (fun _ : Bool ↦ 1) id=0 ∧ counter (fun _ : Bool ↦ 1) (fun _ ↦ true)=4 := by
  norm_num [counter,Fintype.sum_bool]
end PartiallyRevealedSignCounterTest
