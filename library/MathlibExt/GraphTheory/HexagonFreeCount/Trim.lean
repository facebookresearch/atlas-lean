/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HexagonFreeCount.CutSum
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Trimming high degrees

Deleting the edges incident to vertices above a degree threshold preserves the vertex set.
The asymmetric cut estimate bounds the number of lost edges.
-/

public section

namespace MathlibExt.GraphTheory.HexagonFreeCount

open Finset SimpleGraph

open Classical in
/-- **Bounded-degree spanning subgraph.** In a hexagon-free graph on $n\ge2$ vertices, if
$4n<a^2b$, deleting at most $8(b+2)n$ edges leaves a spanning subgraph whose degrees are all
at most $8(a+3)$. -/
theorem bounded_degree_subgraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (free : (cycleGraph 6).Free G) {a b : ℕ} (hn : 2 ≤ Fintype.card V)
    (hab : 4 * Fintype.card V < a * a * b) :
    ∃ H ≤ G, (∀ x, H.degree x ≤ 8 * (a + 3)) ∧
      G.edgeFinset.card ≤ H.edgeFinset.card + 8 * ((b + 2) * Fintype.card V) := by
  classical
  let s := univ.filter fun x => 8 * (a + 3) ≤ G.degree x
  let E := s.biUnion (fun x => G.incidenceFinset x)
  let H := G.deleteEdges (↑E : Set (Sym2 V))
  let instH : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  have leHG : H ≤ G := G.deleteEdges_le _
  refine ⟨H, leHG, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ s
    · have iso : H.IsIsolated x := by
        intro y h
        obtain ⟨hxy, hkeep⟩ := deleteEdges_adj.mp h
        apply hkeep
        apply mem_biUnion.mpr
        exact ⟨x, hx, mem_incidenceFinset.mpr (by simp [hxy])⟩
      simp [iso]
    · exact (H.degree_le_of_le leHG).trans (Nat.le_of_lt (Nat.lt_of_not_ge
        (fun h => hx (mem_filter.mpr ⟨mem_univ _, h⟩))))
  · have hE : E ⊆ G.edgeFinset := by
      intro e he
      obtain ⟨x, _, hx⟩ := mem_biUnion.mp he
      exact G.incidenceFinset_subset x hx
    have cnt := card_sdiff_add_card_eq_card hE
    have hcut : E.card ≤ ∑ x ∈ s, G.degree x := by
      simpa only [card_incidenceFinset_eq_degree] using
        card_biUnion_le (s := s) (t := fun x => G.incidenceFinset x)
    have hh := high_degree_sum_le free s hn hab (fun x hx => (mem_filter.mp hx).2)
    simp only [H, edgeFinset_deleteEdges]
    omega

end MathlibExt.GraphTheory.HexagonFreeCount
