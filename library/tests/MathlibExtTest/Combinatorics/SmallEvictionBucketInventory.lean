/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SmallEvictionBucketInventory
import Mathlib.Tactic

/-! # Truncated eviction audits for anonymous bucket fibers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, finite dictionary addresses, pp. 66–67. Vadhan describes finite dictionaries stored by address. The one-bit loss-of-occupancy oracle and its truncated identifiability are proved here. -/

open MathlibExt.Combinatorics.SmallEvictionBucketInventory
namespace SmallEvictionBucketInventoryTest
-- Deleting `true` alone does not empty this shared bucket, but deleting both keys does.
example : ¬dark (fun _ : Bool ↦ true) {true} ∧ dark (fun _ : Bool ↦ true) {true,false} := by
  constructor
  · rintro ⟨i,h⟩; simpa using h false rfl
  · exact ⟨true,by intro j _; cases j <;> simp⟩
end SmallEvictionBucketInventoryTest
