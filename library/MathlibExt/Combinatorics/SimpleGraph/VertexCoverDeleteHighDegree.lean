/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.VertexCoverHighDegree

/-!
# Deleting a high-degree vertex from a vertex cover problem
-/

public section

namespace SimpleGraph

/-- Let `G` be a finite simple graph, `b` a positive integer, and `v` a vertex whose degree
exceeds `b`. Then `G` has a vertex cover of size at most `b` if and only if the graph induced
on all vertices other than `v` has a vertex cover of size at most `b - 1`. The enumeration of
the neighbors of `v` is used to define its degree.

Source: [M. Cygan et al., *Parameterized Algorithms* (authors' version dated May 30, 2016,
§2.1, p. 18 (safety), and §2.2.1, p. 21 (reduction VC.2 and the
observation preceding it))][cygan2015parameterized] (not read; unverified). -/
theorem vertexCover_iff_delete_of_lt_degree {V : Type*} [Finite V] (G : SimpleGraph V)
    {v : V} [Fintype (G.neighborSet v)] {b : ℕ} (hb : 1 ≤ b) (hdeg : b < G.degree v) :
    (∃ C : Finset V, G.IsVertexCover ↑C ∧ C.card ≤ b) ↔
      ∃ D : Finset {x : V // x ≠ v}, (G.induce {x | x ≠ v}).IsVertexCover ↑D ∧
        D.card ≤ b - 1 := by
  classical
  constructor
  · rintro ⟨C, hC, hcard⟩
    rw [← ncard_neighborSet] at hdeg
    let vertices := Fintype.ofFinite V
    have hv : v ∈ C :=
      G.mem_of_card_le_of_lt_degree C hC hcard (by rwa [← ncard_neighborSet])
    refine ⟨C.subtype (· ≠ v), ?_, ?_⟩
    · have h := hC.preimage (Embedding.induce (G := G) {x | x ≠ v})
      exact h.subset fun _ hx => Finset.mem_subtype.mpr hx
    · rw [Finset.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem hv]
      exact Nat.sub_le_sub_right hcard 1
  · rintro ⟨D, hD, hcard⟩
    refine ⟨insert v (D.image Subtype.val), ?_, ?_⟩
    · rw [Finset.coe_insert, Finset.coe_image]
      intro x y hxy
      by_cases hx : x = v
      · exact Or.inl (Or.inl hx)
      by_cases hy : y = v
      · exact Or.inr (Or.inl hy)
      rcases hD (show (G.induce {x | x ≠ v}).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy) with h | h
      · exact Or.inl (Or.inr ⟨_, h, rfl⟩)
      · exact Or.inr (Or.inr ⟨_, h, rfl⟩)
    · calc
        _ ≤ (D.image Subtype.val).card + 1 := Finset.card_insert_le _ _
        _ ≤ D.card + 1 := Nat.succ_le_succ Finset.card_image_le
        _ ≤ b := by omega

end SimpleGraph
