/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.BergeOddPath

/-! # Tests for Berge graphs and odd paths in them -/

namespace MathlibExtTest.BergeGraph

open SimpleGraph

-- The five-cycle is an odd hole.
example : ¬(cycleGraph 5).IsBerge := fun h => (h 5 le_rfl (by decide)).1.false .refl

private theorem isBerge_bot {V : Type*} : (⊥ : SimpleGraph V).IsBerge := by
  intro k hk _
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 5 := ⟨k - 5, by omega⟩
  refine ⟨⟨fun f => ?_⟩, ⟨fun f => ?_⟩⟩
  · have edge : (cycleGraph (n + 5)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      rw [cycleGraph_adj', Fin.val_sub, Fin.val_sub]
      right
      simp
    exact f.map_adj_iff.mpr edge
  · have far : ¬(cycleGraph (n + 5)).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ := fun h => by
      have := cycleGraph_adj_val h
      dsimp only at this
      omega
    refine far (f.map_adj_iff.mp ⟨f.injective.ne fun e => ?_, id⟩)
    have := congrArg Fin.val e
    dsimp only at this
    omega

-- Graphs with no edges are Berge, and so are complete graphs.
example {V : Type*} : (⊥ : SimpleGraph V).IsBerge ∧ (⊤ : SimpleGraph V).IsBerge :=
  ⟨isBerge_bot, by simpa using (isBerge_bot (V := V)).compl⟩

-- For a single vertex and a path of three edges only the first conclusion can hold.
example {V : Type*} {G : SimpleGraph V} (hG : G.IsBerge) (p : pathGraph 4 ↪g G) {x : V}
    (off : ∀ i, p i ≠ x) (first : G.Adj x (p 0)) (last : G.Adj x (p 3)) :
    ∃ i j : Fin 4, j.val = i.val + 1 ∧ G.Adj x (p i) ∧ G.Adj x (p j) := by
  rcases hG.odd_path_attachment (X := {x}) (Set.finite_singleton x)
      (by rintro ⟨a, rfl⟩ ⟨b, rfl⟩; exact .refl _) p (by decide) off
      (by rintro _ rfl; exact first) (by rintro _ rfl; exact last) with
    ⟨i, j, e, h⟩ | ⟨-, m, q, odd, ⟨i, j, hi, hj, e₀, e₁⟩, inside⟩ | ⟨h, -⟩
  · exact ⟨i, j, e, h x rfl⟩
  · have edge : G.Adj (p i) (p j) := p.map_adj_iff.mpr (pathGraph_adj.mpr (.inl (by omega)))
    exfalso
    obtain ⟨k, rfl⟩ := odd
    rcases Nat.eq_zero_or_pos k with rfl | big
    · have apart : Gᶜ.Adj (p i) (p j) := by
        rw [← e₀, ← e₁]
        exact q.map_adj_iff.mpr (pathGraph_adj.mpr (.inl rfl))
      exact apart.2 edge
    · have a := inside ⟨1, by omega⟩ (by simp) (by dsimp only; omega)
      have b := inside ⟨2, by omega⟩ (by simp) (by dsimp only; omega)
      have same := q.injective ((show q _ = x from a).trans (show q _ = x from b).symm)
      have := congrArg Fin.val same
      dsimp only at this
      omega
  · omega

-- A path with one edge is allowed; then the first conclusion holds.
example {V : Type*} {G : SimpleGraph V} (hG : G.IsBerge) (p : pathGraph 2 ↪g G) {x : V}
    (off : ∀ i, p i ≠ x) (first : G.Adj x (p 0)) (last : G.Adj x (p 1)) :
    ∃ i j : Fin 2, j.val = i.val + 1 ∧ G.Adj x (p i) ∧ G.Adj x (p j) := by
  rcases hG.odd_path_attachment (X := {x}) (Set.finite_singleton x)
      (by rintro ⟨a, rfl⟩ ⟨b, rfl⟩; exact .refl _) p odd_one off
      (by rintro _ rfl; exact first) (by rintro _ rfl; exact last) with
    ⟨i, j, e, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact ⟨i, j, e, h x rfl⟩
  · omega
  · omega

end MathlibExtTest.BergeGraph
