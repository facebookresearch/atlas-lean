/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Data.Finset.Preimage

/-! # Vertex cover after deleting an isolated vertex -/

@[expose] public section

namespace SimpleGraph

/-- For a vertex `v` of degree zero in a finite simple graph, a vertex cover of size at most `b`
exists if and only if one of size at most `b` exists in the graph induced on the other
vertices. This includes budget zero and deletion of the only vertex.

Source: [M. Cygan et al., *Parameterized Algorithms* (§2.1, p. 18, safety, and §2.2.1,
p. 21, reduction VC.1 and the observation preceding it)][cygan2015parameterized]
(not read; unverified)
-/
theorem exists_isVertexCover_iff_induce_compl_singleton_of_degree_eq_zero
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (hv : G.degree v = 0) (b : ℕ) :
    (∃ C : Finset V, G.IsVertexCover ↑C ∧ C.card ≤ b) ↔
      ∃ C : Finset ({v}ᶜ : Set V), (G.induce {v}ᶜ).IsVertexCover ↑C ∧ C.card ≤ b := by
  classical
  let f : G.induce {v}ᶜ ↪g G := Embedding.induce _
  constructor
  · rintro ⟨C, hC, hb⟩
    refine ⟨C.preimage f f.injective.injOn, ?_, ?_⟩
    · rw [Finset.coe_preimage]
      exact hC.preimage f
    · rw [Finset.card_preimage]
      exact (Finset.card_filter_le _ _).trans hb
  · rintro ⟨C, hC, hb⟩
    refine ⟨C.map f.toEmbedding, ?_, by rwa [Finset.card_map]⟩
    have isolated := (G.degree_eq_zero_iff_notMem_support v).mp hv
    intro x y hxy
    have hx : x ≠ v := fun he => isolated (he ▸ hxy.mem_support_left)
    have hy : y ≠ v := fun he => isolated (he ▸ hxy.mem_support_right)
    rcases hC (show (G.induce {v}ᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy) with h | h
    · exact Or.inl (Finset.mem_map.mpr ⟨_, h, rfl⟩)
    · exact Or.inr (Finset.mem_map.mpr ⟨_, h, rfl⟩)

end SimpleGraph
