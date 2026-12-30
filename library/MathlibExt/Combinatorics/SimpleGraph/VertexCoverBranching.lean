/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Data.Set.Card

/-!
# Branching on an edge for vertex cover
-/

public section

namespace SimpleGraph

/-- Let `uv` be an edge of a finite simple graph `G` and let `k ≥ 1`. Then `G` has a vertex
cover of size at most `k` if and only if deleting `u` or deleting `v` leaves an induced graph
with a vertex cover of size at most `k - 1`. For each endpoint, adjoining it to the image of
any cover of the remaining graph gives a cover of `G` with exactly one more vertex.

Source: [M. Cygan et al., *Parameterized Algorithms* (authors' version dated May 30, 2016,
§1, pp. 5–6)][cygan2015parameterized] (not read; unverified). -/
theorem vertexCover_branch_on_edge {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} (huv : G.Adj u v) {k : ℕ} (hk : 1 ≤ k) :
    ((∃ C, G.IsVertexCover C ∧ C.ncard ≤ k) ↔
      (∃ D, (G.induce {x | x ≠ u}).IsVertexCover D ∧ D.ncard ≤ k - 1) ∨
      (∃ D, (G.induce {x | x ≠ v}).IsVertexCover D ∧ D.ncard ≤ k - 1)) ∧
    (∀ D, (G.induce {x | x ≠ u}).IsVertexCover D →
      G.IsVertexCover (insert u (Subtype.val '' D)) ∧
      (insert u (Subtype.val '' D)).ncard = D.ncard + 1) ∧
    (∀ D, (G.induce {x | x ≠ v}).IsVertexCover D →
      G.IsVertexCover (insert v (Subtype.val '' D)) ∧
      (insert v (Subtype.val '' D)).ncard = D.ncard + 1) := by
  have extend (w : V) (D : Set {x : V // x ≠ w}) (hD : (G.induce {x | x ≠ w}).IsVertexCover D) :
      G.IsVertexCover (insert w (Subtype.val '' D)) ∧
        (insert w (Subtype.val '' D)).ncard = D.ncard + 1 := by
    constructor
    · intro a b hab
      by_cases ha : a = w
      · exact Or.inl (Or.inl ha)
      by_cases hb : b = w
      · exact Or.inr (Or.inl hb)
      rcases hD (show (G.induce {x | x ≠ w}).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab) with h | h
      · exact Or.inl (Or.inr ⟨_, h, rfl⟩)
      · exact Or.inr (Or.inr ⟨_, h, rfl⟩)
    · rw [Set.ncard_insert_of_notMem, Set.ncard_image_of_injective _ Subtype.val_injective]
      rintro ⟨a, _, he⟩
      exact a.property he
  refine ⟨⟨?_, ?_⟩, extend u, extend v⟩
  · rintro ⟨C, hC, hcard⟩
    have delete (w : V) (hw : w ∈ C) :
        ∃ D, (G.induce {x | x ≠ w}).IsVertexCover D ∧ D.ncard ≤ k - 1 := by
      refine ⟨Subtype.val ⁻¹' C, hC.preimage (Embedding.induce (G := G) {x | x ≠ w}), ?_⟩
      calc
        _ = (C \ {w}).ncard := Set.ncard_subtype (· ≠ w) C
        _ = C.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hw
        _ ≤ k - 1 := Nat.sub_le_sub_right hcard 1
    exact (hC huv).imp (delete u) (delete v)
  · have restore (w : V) :
        (∃ D, (G.induce {x | x ≠ w}).IsVertexCover D ∧ D.ncard ≤ k - 1) →
          ∃ C, G.IsVertexCover C ∧ C.ncard ≤ k := by
      rintro ⟨D, hD, hcard⟩
      obtain ⟨hC, hsize⟩ := extend w D hD
      exact ⟨_, hC, by omega⟩
    exact Or.rec (restore u) (restore v)

end SimpleGraph
