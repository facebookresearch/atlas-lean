/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Combinatorics.Enumerative.NaplesRootedNoncrossingPartitions
import Mathlib.Tactic.NormNum

/-! # Root block sizes for descending strictly Naples preferences -/

open MetaMathlibExt NoncrossingPartition Finset

-- The first nontrivial family with two vertices outside the root. Whether those vertices
-- share a block or not matters: the cardinality is 14, not just a choice of root vertices.
example : (univ.filter fun P : NoncrossingPartition 6 => (block P 0).card = 4).card = 14 := by
  rw [← descendingStrictNaplesCount_eq_card_noncrossingPartition (n := 4) (k := 1) (by decide)]
  have h := (descendingNaplesCount_eq_choose (n := 4) (k := 1) (by decide) (by decide)).2
  norm_num [Nat.choose] at h; exact_mod_cast h

-- The root is the block containing the first vertex, not an arbitrarily marked block. This
-- explicit six-vertex partition has root {0,2,4,5} and the two intervening singleton blocks.
open MetaMathlibExt.RootBlock in
example : ∃ P : NoncrossingPartition 6, block P 0 = {0, 2, 4, 5} ∧ block P 1 = {1} ∧
    block P 3 = {3} := by
  let z : BinaryTree Unit := .nil
  let single := BinaryTree.node () z z
  let t : Sized 6 := ⟨.node () single (.node () single (.node () z single)), rfl⟩
  refine ⟨toNC t, ?_, ?_, ?_⟩ <;> ext j <;> change j ∈ (partition t).part _ ↔ _ <;>
    rw [mem_part] <;> fin_cases j <;> decide
