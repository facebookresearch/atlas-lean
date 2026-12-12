/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Matching.EdgeDomination
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! A minimum edge-dominating set of the square need not be a matching. -/

namespace SimpleGraph.EdgeDominationTests

private abbrev square := cycleGraph 4
private def adjacentPair : Finset (Sym2 (Fin 4)) := {s(0,1), s(1,2)}

private theorem pair_dominates : square.IsEdgeDominatingFamily adjacentPair := by
  constructor
  · intro e he
    simp only [adjacentPair, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> decide
  · rintro ⟨⟨u,v⟩, h⟩
    obtain ⟨e, mem, hit⟩ := (by decide : ∀ u v : Fin 4, square.Adj u v →
      ∃ e ∈ adjacentPair, ∃ x : Fin 4, x ∈ e ∧ x ∈ s(u,v)) u v h
    have valid : e ∈ square.edgeSet := by
      simp only [adjacentPair, Finset.mem_insert, Finset.mem_singleton] at mem
      rcases mem with rfl | rfl <;> decide
    by_cases eq : e = s(u,v)
    · exact Or.inl (show s(u,v) ∈ adjacentPair from eq ▸ mem)
    · exact Or.inr ⟨⟨e, valid⟩, mem, lineGraph_adj_iff_exists.mpr
        ⟨fun h => eq (congrArg Subtype.val h), hit⟩⟩

private theorem two_le (D : Finset (Sym2 (Fin 4))) (dom : square.IsEdgeDominatingFamily D) :
    2 ≤ D.card := by
  have cover (x y : Fin 4) (adj : square.Adj x y) :
      ∃ e ∈ D, ∃ z : Fin 4, z ∈ e ∧ z ∈ s(x,y) := by
    rcases dom.2 ⟨s(x,y), adj⟩ with mem | ⟨e, mem, he⟩
    · exact ⟨_, mem, x, Sym2.mem_mk_left .., Sym2.mem_mk_left ..⟩
    · exact ⟨e.val, mem, (lineGraph_adj_iff_exists.mp he).2⟩
  obtain ⟨e, he, _⟩ := cover 0 1 (by decide)
  have pos := Finset.card_pos.mpr ⟨e, he⟩
  by_contra! small
  obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp (show D.card = 1 by omega)
  obtain ⟨u,v⟩ := z
  obtain ⟨p,q,pq,dis⟩ := (by decide : ∀ u v : Fin 4, square.Adj u v →
    ∃ p q, square.Adj p q ∧ ¬ ∃ x : Fin 4, x ∈ s(u,v) ∧ x ∈ s(p,q)) u v
      (dom.1 _ (Finset.mem_singleton_self _))
  obtain ⟨f, hf, touch⟩ := cover p q pq
  obtain rfl := Finset.mem_singleton.mp hf
  exact dis touch

-- The displayed family has least size two. Its members share vertex 1, so it is
-- not the edge set of *any* matching despite attaining the domination minimum.
example : IsLeast {k : ℕ | ∃ D, square.IsEdgeDominatingFamily D ∧ D.card = k} adjacentPair.card ∧
    ¬ ∃ M : square.Subgraph, M.IsMatching ∧ M.edgeSet = (adjacentPair : Set (Sym2 (Fin 4))) := by
  refine ⟨⟨⟨adjacentPair, pair_dominates, rfl⟩, ?_⟩, ?_⟩
  · rintro k ⟨D, hD, rfl⟩; exact two_le D hD
  · rintro ⟨M, hm, he⟩
    have h₁ : M.Adj 0 1 := M.mem_edgeSet.mp (he.symm ▸ (by decide : s(0,1) ∈ adjacentPair))
    have h₂ : M.Adj 1 2 := M.mem_edgeSet.mp (he.symm ▸ (by decide : s(1,2) ∈ adjacentPair))
    exact (by decide : (0 : Fin 4) ≠ 2) (hm.eq_of_adj_left h₁.symm h₂)

-- An actual maximal matching *of that same size* nevertheless exists.
example : ∃ M : square.Subgraph, Maximal Subgraph.IsMatching M ∧ M.edgeSet.ncard = 2 := by
  obtain ⟨M, hm, le⟩ := (square.edgeDomination_iff_maximalMatching 2).mp
    ⟨adjacentPair, pair_dominates, by decide⟩
  exact ⟨M, hm, le_antisymm le (by
    rw [Set.ncard_eq_toFinset_card]; exact two_le _ (edgeSet_isEdgeDominatingFamily hm))⟩

end SimpleGraph.EdgeDominationTests
