/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.LastWriterSnapshotOrder
import Mathlib.Tactic

/-! # Common write orders behind bucket snapshots

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, direct-address hash storage, pp. 66–67. Vadhan discusses dictionary hashing with distinct addresses. The inverse last-writer problem with collisions is proved here. -/

open MathlibExt.Combinatorics.LastWriterSnapshotOrder
namespace LastWriterSnapshotOrderTest
-- One bucket containing both keys can have the true key as its last writer.
example : explains (fun _ : Unit ↦ (Finset.univ : Finset Bool)) (fun _ ↦ true)
    (fun b ↦ if b then 1 else 0) := by
  refine ⟨by simp,?_,?_⟩
  · intro a b; cases a <;> cases b <;> decide
  · intro _ i _ ne; cases i <;> simp_all
end LastWriterSnapshotOrderTest
