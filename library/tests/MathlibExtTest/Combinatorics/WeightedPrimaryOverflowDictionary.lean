/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WeightedPrimaryOverflowDictionary
import Mathlib.Tactic

/-! # Weighted hits of primary and overflow storage

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static dictionary example, pp. 66–67. Vadhan seeks collision-free lookup for every stored key. This partial-coverage objective optimizes hit mass when bucket collisions and limited overflow are permitted. -/

open MathlibExt.Combinatorics.WeightedPrimaryOverflowDictionary Finset
namespace WeightedPrimaryOverflowDictionaryTest
-- Either row could take the single overflow slot; the larger leftover query weight is
-- in the false row. Primary weights alone would not decide this allocation.
private def w (b i : Bool) : ℝ := if b then (if i then 1 else 9) else (if i then 4 else 6)
example : ledger w (fun b ↦ if b then {false} else univ) = (1,19) ∧
    ledger w (fun b ↦ if b then univ else {false}) = (1,16) := by
  norm_num [ledger,w,Fintype.sum_bool,Finset.sum_insert]
end WeightedPrimaryOverflowDictionaryTest
