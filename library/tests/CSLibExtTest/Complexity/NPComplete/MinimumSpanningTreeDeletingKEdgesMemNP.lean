/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdgesMemNP
import Mathlib.Tactic.FinCases

/-! # Deletions in a triangle with two zero-weight edges -/

namespace CSLibExtTest.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdgesMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdges

private abbrev triangle (k : ℕ) : MinimumSpanningTreeDeletingKEdgesInstance :=
  (3, [(0, 2, 0), (0, 1, 0), (1, 2, 7)], k, 7)

-- Deleting the first edge forces the edge of weight seven, including in a minimum tree.
private theorem one : minimumSpanningTreeDeletingKEdgesDec (bitEncode (triangle 1)) = true := by
  let P := [(0, 1, 0), (1, 2, 7)]
  have hp : (edgesGraph 3 P).IsTree := by
    have eq : edgesGraph 3 P = SimpleGraph.pathGraph 3 := by
      ext u v
      fin_cases u <;> fin_cases v <;>
        simp [edgesGraph, Cslib.Complexity.Karp.edgeGraph, P, SimpleGraph.pathGraph_adj]
    rw [eq]
    exact SimpleGraph.isTree_pathGraph_add_one 2
  have sub : edgesGraph 3 P ≤ edgesGraph 3 (triangle 1).2.1 := by
    intro u v
    simp only [P, edgesGraph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
      List.map_cons, List.mem_cons]
    tauto
  simp only [minimumSpanningTreeDeletingKEdgesDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by decide, hp.connected.mono sub, by decide⟩, [(0, 2, 0)], by decide, rfl, P,
    ⟨List.Sublist.refl _, hp⟩, fun U hU => ?_, le_rfl⟩
  have hu : U.Sublist P := hU.1
  obtain ⟨v, hv⟩ := hU.2.connected.preconnected.exists_adj_of_nontrivial 2
  change (edgesGraph 3 U).Adj 2 v at hv
  rw [edgesGraph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hv
  have hm : (1, 2, 7) ∈ U := by
    rcases hv.2 with h | h <;> obtain ⟨e, he, eq⟩ := List.mem_map.mp h <;>
      have := hu.subset he <;> simp [P] at this <;> rcases this with rfl | rfl <;> simp_all
  exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun e => e.2.2) hm)

-- Deleting all three edges does not count as an infinite minimum weight.
private theorem three : minimumSpanningTreeDeletingKEdgesDec (bitEncode (triangle 3)) = false := by
  simp only [minimumSpanningTreeDeletingKEdgesDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, D, hd, hl, T, ⟨ht, tree⟩, -⟩
  obtain rfl : D = (triangle 3).2.1 := hd.eq_of_length hl
  have ht' : T.Sublist [] := ht
  obtain rfl := List.sublist_nil.mp ht'
  obtain ⟨_, h⟩ := tree.connected.preconnected.exists_adj_of_nontrivial 0
  simp [edgesGraph, Cslib.Complexity.Karp.edgeGraph] at h

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧ ∀ k ∈ [1, 3],
      (∃ w : List Bool, w.length ≤ p.eval (bitEncode (triangle k)).length ∧
        V (bitEncode (triangle k), w) = true) ↔ k = 1 := by
  obtain ⟨p, V, hp, hv⟩ := minimumSpanningTreeDeletingKEdges_mem_NP
  refine ⟨p, V, hp, fun k hk => ?_⟩
  rw [← hv]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;> simp [one, three]

end CSLibExtTest.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdgesMemNP
