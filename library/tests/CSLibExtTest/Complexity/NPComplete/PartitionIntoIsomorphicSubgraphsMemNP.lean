/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoIsomorphicSubgraphsMemNP

/-!
# Sparse inputs to PARTITION INTO ISOMORPHIC SUBGRAPHS

The same verifier accepts arbitrarily many singleton copies with a short certificate and
rejects odd vertex counts for a two-vertex pattern, even when both edge lists are empty.
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoIsomorphicSubgraphsMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoIsomorphicSubgraphs

private def emptyEdges (n m : ℕ) :=
  bitEncode ((n, [], m, []) : PartitionIntoIsomorphicSubgraphsInstance)

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V ∧
    (∀ n : ℕ, 0 < n → ∃ w : List Bool, w.length ≤ p.eval (emptyEdges n 1).length ∧
      V (emptyEdges n 1, w) = true) ∧
    ∀ n : ℕ, ¬ ∃ w : List Bool, w.length ≤ p.eval (emptyEdges (2 * n + 1) 2).length ∧
      V (emptyEdges (2 * n + 1) 2, w) = true := by
  obtain ⟨p, V, hV, h⟩ := partitionIntoIsomorphicSubgraphs_mem_NP
  refine ⟨p, V, hV, fun n hn => (h _).mp ?_, fun n => ?_⟩
  · simp only [emptyEdges, partitionIntoIsomorphicSubgraphsDec, bitDecode_bitEncode,
      decide_eq_true_eq]
    refine ⟨⟨by simp, by simp, n, hn, (Nat.mul_one n).symm⟩, n, hn, id, fun k => ?_⟩
    refine ⟨⟨fun _ => ⟨k, rfl⟩, fun h => ?_⟩, fun _ _ _ => Subsingleton.elim _ _, ?_⟩
    · exact (h.ne (Subsingleton.elim _ _)).elim
    · exact fun v => ⟨0, Subtype.ext (Eq.symm v.property)⟩
  · rw [← h]
    simp only [emptyEdges, partitionIntoIsomorphicSubgraphsDec, bitDecode_bitEncode,
      decide_eq_true_eq]
    rintro ⟨⟨-, -, q, -, he⟩, -⟩
    change 2 * n + 1 = q * 2 at he
    omega

end CSLibExtTest.Complexity.NPComplete.PartitionIntoIsomorphicSubgraphsMemNP
