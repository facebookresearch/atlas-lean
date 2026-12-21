/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoInducedIsomorphicSubgraphsMemNP

/-!
# Sparse instances of partition into induced isomorphic subgraphs

Taking singletons must work even when the number of blocks is exponential in its bit length.
The empty pattern is also legal on an empty host.
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoInducedIsomorphicSubgraphsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoInducedIsomorphicSubgraphs

example (n : ℕ) (hn : 0 < n) : partitionIntoInducedIsomorphicSubgraphsDec
    (bitEncode ((n, [], 1, []) : PartitionIntoInducedIsomorphicSubgraphsInstance)) = true := by
  simp only [partitionIntoInducedIsomorphicSubgraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp, by simp, n, hn, by simp⟩, n, hn, id, fun k => ?_⟩
  refine ⟨⟨⟨fun _ => ⟨k, rfl⟩, fun _ => 0, fun _ => Subsingleton.elim _ _, ?_⟩, ?_⟩⟩
  · exact fun v => Subtype.ext (Eq.symm v.property)
  · intro a b
    rw [Subsingleton.elim a b]
    simp

example : partitionIntoInducedIsomorphicSubgraphsDec
    (bitEncode ((0, [], 0, []) : PartitionIntoInducedIsomorphicSubgraphsInstance)) = true := by
  simp only [partitionIntoInducedIsomorphicSubgraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp, by simp, 1, by decide, rfl⟩, 1, by decide, Fin.elim0, fun k => ?_⟩
  exact ⟨⟨⟨Fin.elim0, Subtype.val, fun a => Fin.elim0 a, fun v => Fin.elim0 v.val⟩,
    fun {a} => Fin.elim0 a⟩⟩

example : partitionIntoInducedIsomorphicSubgraphsDec ∈ Cslib.Complexity.NP :=
  partitionIntoInducedIsomorphicSubgraphs_mem_NP

end CSLibExtTest.Complexity.NPComplete.PartitionIntoInducedIsomorphicSubgraphsMemNP
