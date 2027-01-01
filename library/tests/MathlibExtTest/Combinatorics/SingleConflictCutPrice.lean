/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SingleConflictCutPrice
import Mathlib.Tactic

/-! # A single conflicting edge and the terminal cut threshold

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37 and Computational Problem 2.38, pp. 31–32. Vadhan formulates the ordinary unweighted MaxCut problem. This signed weighted single-conflict sensitivity theorem is proved here. -/

open MathlibExt.Combinatorics.SingleConflictCutPrice
namespace SingleConflictCutPriceTest
-- A terminal cut separating the two endpoints of one old edge pays its whole weight.
example : boundary (fun _ : Unit ↦ (false,true)) (fun _ ↦ 3) {false}=3 := by norm_num [boundary]
end SingleConflictCutPriceTest
