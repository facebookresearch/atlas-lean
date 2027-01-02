/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SharedPriorityResidencyRepair
import Mathlib.Tactic

/-! # Consistency of bucket residents with one global priority

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, dictionary writes and collisions, pp. 66–67. Vadhan describes dictionary writes at hashed addresses and their collisions. The shared-order residency rule, consistency test and weighted repair recursion are proved here. -/

open MathlibExt.Combinatorics.SharedPriorityResidencyRepair
namespace SharedPriorityResidencyRepairTest
-- Two requests for opposite residents in one two-key bucket cannot both score.
example : score (Finset.univ : Finset Bool) (fun _ ↦ Finset.univ) (fun _ ↦ 1) id Finset.univ
    (fun b ↦ b.toNat)=1 := by decide
end SharedPriorityResidencyRepairTest
