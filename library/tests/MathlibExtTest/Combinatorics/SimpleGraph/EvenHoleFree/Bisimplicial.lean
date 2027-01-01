/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.EvenHoleFree.Bisimplicial

/-!
# Even-hole-free graphs and bisimplicial vertices: tests

The cycle on five vertices is even-hole-free and the cycle on four vertices is not. No vertex of the
complete bipartite graph with two parts of three vertices is bisimplicial, so by
`SimpleGraph.EvenHoleFree.exists_isBisimplicial` this graph is not even-hole-free.
-/

open SimpleGraph

namespace MathlibExtTest.Combinatorics.SimpleGraph.EvenHoleFree.Bisimplicial

private theorem cycleGraph_five : (cycleGraph 5).EvenHoleFree := by
  rintro k hk ⟨f⟩
  have h := Fintype.card_le_of_embedding f.toEmbedding
  simp only [Fintype.card_fin] at h
  obtain rfl : k = 2 := by omega
  have key : ∀ a b c d : Fin 5, (cycleGraph 5).Adj a b → (cycleGraph 5).Adj b c →
      (cycleGraph 5).Adj c d → (cycleGraph 5).Adj d a → a = c ∨ b = d := by decide
  have adj {i j : Fin (2 * 2)} (hij : (cycleGraph (2 * 2)).Adj i j) :
      (cycleGraph 5).Adj (f i) (f j) := f.map_adj_iff.2 hij
  rcases key (f 0) (f 1) (f 2) (f 3) (adj (by decide)) (adj (by decide)) (adj (by decide))
    (adj (by decide)) with h | h
  · exact absurd (f.injective h) (by decide)
  · exact absurd (f.injective h) (by decide)

example : ∃ v, (cycleGraph 5).IsBisimplicial v := cycleGraph_five.exists_isBisimplicial

example : ¬ (cycleGraph 4).EvenHoleFree := fun h ↦ h 2 le_rfl .rfl

private theorem not_isBisimplicial (v : Fin 3 ⊕ Fin 3) :
    ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).IsBisimplicial v := by
  rintro ⟨C₁, C₂, h₁, h₂, h⟩
  have cover (w) (hw : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj v w) : w ∈ C₁ ∨ w ∈ C₂ := by
    rw [← Set.mem_union, ← h]; exact hw
  -- two of the three neighbours of `v` would lie in the same clique
  have two (g : Fin 3 → Fin 3 ⊕ Fin 3) (hg : ∀ i, (completeBipartiteGraph _ _).Adj v (g i))
      (hi : ∀ i j, i ≠ j → g i ≠ g j) (hn : ∀ i j, ¬ (completeBipartiteGraph _ _).Adj (g i) (g j)) :
      False := by
    rcases cover _ (hg 0) with h0 | h0 <;> rcases cover _ (hg 1) with h1 | h1 <;>
      rcases cover _ (hg 2) with h2 | h2
    all_goals first
      | exact hn 0 1 (h₁ h0 h1 (hi 0 1 (by decide)))
      | exact hn 0 2 (h₁ h0 h2 (hi 0 2 (by decide)))
      | exact hn 1 2 (h₁ h1 h2 (hi 1 2 (by decide)))
      | exact hn 0 1 (h₂ h0 h1 (hi 0 1 (by decide)))
      | exact hn 0 2 (h₂ h0 h2 (hi 0 2 (by decide)))
      | exact hn 1 2 (h₂ h1 h2 (hi 1 2 (by decide)))
  rcases v with a | b
  · exact two Sum.inr (by simp) (by simp) (by simp)
  · exact two Sum.inl (by simp) (by simp) (by simp)

example : ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).EvenHoleFree := fun h ↦
  let ⟨v, hv⟩ := h.exists_isBisimplicial
  not_isBisimplicial v hv

-- the general statement, for a finite type in any universe
example {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V} (hG : G.EvenHoleFree) :
    ∃ v, G.IsBisimplicial v := hG.exists_isBisimplicial

end MathlibExtTest.Combinatorics.SimpleGraph.EvenHoleFree.Bisimplicial
