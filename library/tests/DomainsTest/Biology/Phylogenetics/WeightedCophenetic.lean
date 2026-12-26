/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Phylogenetics.WeightedCophenetic

/-! Tests of the singleton tree and a three-vertex block with a shortcut. -/

namespace DomainsTest.Biology.Phylogenetics.WeightedCophenetic

open Domains.Biology.Phylogenetics.WeightedCophenetic Finset

-- A single taxon gives no pairs, even for the unconditional root term.
example {V : Type*} [Fintype V] [Subsingleton V] {G : Digraph V} {r : V}
    (ht : G.IsRootedTree r) (ε : Set.Icc (0 : ℝ) 2) : weightedTotalCophenetic G r ε = 0 := by
  classical
  have hb : ∀ v, (G.childrenOf v).card ≠ 1 := by
    intro v
    have he : G.childrenOf v = ∅ := by
      ext u
      rw [Digraph.mem_childrenOf, Subsingleton.elim u r]
      simp [ht.2.1]
    simp [he]
  have hl : G.leaves.card < 2 := (card_le_one_of_subsingleton _).trans_lt (by decide)
  have hp : G.leaves.powersetCard 2 = ∅ := by
    rw [← card_eq_zero, card_powersetCard, Nat.choose_eq_zero_of_lt hl]
  simpa [classicalCophenetic, hp, Nat.choose_eq_zero_of_lt hl] using weightedTotal_of_tree ht hb ε

-- Only the induced block is needed for these calculations; exterior arcs play no part.
private def triangleDAG : Digraph (Fin 3) := ⟨(· < ·)⟩

private theorem triangleDescendants (v : Fin 3) :
    triangleDAG.extendedDescendants v = univ.filter (v ≤ ·) := by
  ext u
  simp only [Digraph.mem_extendedDescendants, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    induction h with
    | refl => exact le_rfl
    | tail _ h ih => exact ih.trans (le_of_lt h)
  · intro h
    rcases h.eq_or_lt with rfl | h
    · exact .refl
    · exact .single h

private theorem triangleBlock : IsNontrivialBlock triangleDAG univ := by
  refine ⟨?_, fun _ _ _ ↦ le_top⟩
  have h : triangleDAG.toSimpleGraphInclusive = SimpleGraph.completeGraph (Fin 3) := by
    ext x y
    change (x ≠ y ∧ (x < y ∨ y < x)) ↔ x ≠ y
    exact ⟨And.left, fun hn ↦ ⟨hn, lt_or_gt_of_ne hn⟩⟩
  dsimp only
  rw [h, SimpleGraph.induce_top, SimpleGraph.isVertexConnected_two_iff]
  have hcard : Fintype.card (↑(univ : Finset (Fin 3)) : Set (Fin 3)) = 3 := by simp
  let _ := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < _ by rw [hcard]; decide)
  refine ⟨by omega, SimpleGraph.connected_top, fun x ↦ ?_⟩
  rw [SimpleGraph.induce_top, SimpleGraph.connected_top_iff]
  obtain ⟨y, hy⟩ := exists_ne x
  exact ⟨y, by simpa using hy⟩

private theorem triangleBlockWeight : blockWeight triangleDAG univ 0 = 1 := by
  let s : Finset (Fin 3) := {1, 2}
  have he (d : DecidableEq (Fin 3)) : @Finset.erase _ d univ 0 = s := by
    rw [Subsingleton.elim d (instDecidableEqFin 3)]
    clear d
    decide +kernel
  simp only [blockWeight, triangleDescendants, univ_inter, he]
  decide +kernel

-- The shortcut does not count the bottom vertex twice. The root's weight includes ε once.
example (ε : Set.Icc (0 : ℝ) 2) : vertexWeight triangleDAG ε 0 = ε.val + 1 := by
  classical
  have hb : IsBlockRoot triangleDAG univ 0 := by
    rw [IsBlockRoot, triangleDescendants]
    decide
  have hblocks : (univ.filter fun B ↦ IsNontrivialBlock triangleDAG B ∧
      IsBlockRoot triangleDAG B 0) = {univ} := by
    ext B
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun h ↦ le_antisymm le_top (h.1.2 triangleBlock.1 le_top), ?_⟩
    rintro rfl
    exact ⟨triangleBlock, hb⟩
  simp [vertexWeight, hblocks, triangleBlockWeight]

-- The child in the block is not retained by the middle vertex.
example : relevantChildren triangleDAG 1 = ∅ := by
  classical
  have hn : ¬ IsBlockRoot triangleDAG univ 1 := by
    rw [IsBlockRoot, triangleDescendants]
    decide
  apply eq_empty_of_forall_notMem
  intro u hu
  simp only [relevantChildren, mem_filter] at hu
  exact hu.2 ⟨univ, triangleBlock, mem_univ _, hn, mem_univ _⟩

end DomainsTest.Biology.Phylogenetics.WeightedCophenetic
