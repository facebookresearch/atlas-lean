/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.HakimiOrientation
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fin.VecNotation

open SimpleGraph Finset Digraph.SecondNeighborhood

private abbrev path := pathGraph 4

private lemma path_edges : path.edgeSet.ncard = 3 := by
  rw [← Set.fintypeCard_eq_ncard, ← edgeFinset_card]; decide +kernel

private lemma internal_count (S : Finset (Fin 4)) : (path.induce (S : Set (Fin 4))).edgeSet.ncard =
    (path.edgeFinset.filter fun e => e.toFinset ⊆ S).card := by
  rw [card_filter_edgeFinset_toFinset_subset, edgeFinset_card, Set.fintypeCard_eq_ncard]

-- On 0--1--2--3 the vector (0,0,2,1) has the right total and respects all individual
-- degrees, yet no orientation realizes it: the edge 0--1 has no available tail.
private def bad : Fin 4 → ℕ := ![0, 0, 2, 1]

example : (∑ i, bad i) = path.edgeSet.ncard ∧ (∀ v, bad v ≤ path.degree v) ∧
    ¬∃ D : Digraph (Fin 4), path.IsOrientation D.Adj ∧ ∀ v, outDegree D v = bad v := by
  refine ⟨path_edges ▸ (by decide), by decide +kernel, ?_⟩
  intro hex
  have h := (path.exists_orientation_outDegree_eq_iff bad).mp hex |>.2 {0, 1}
  rw [internal_count] at h
  exact (by decide +kernel : ¬((path.edgeFinset.filter fun e => e.toFinset ⊆ {0, 1}).card ≤
    ∑ v ∈ ({0, 1} : Finset (Fin 4)), bad v)) h

-- With the tail of the first edge available, the subset inequalities certify the
-- realizable vector (1,0,2,0). None of the nonedges is allowed to become an arc.
example : ∃ D : Digraph (Fin 4), path.IsOrientation D.Adj ∧
    ∀ v, outDegree D v = ![1, 0, 2, 0] v := by
  apply (path.exists_orientation_outDegree_eq_iff _).mpr
  refine ⟨path_edges ▸ (by decide), ?_⟩
  simp_rw [internal_count]
  decide +kernel

-- Positive slack is allowed for upper bounds but not for exact degrees.
example : (∃ D : Digraph (Fin 4), path.IsOrientation D.Adj ∧ ∀ v, outDegree D v ≤ 1) ∧
    ¬∃ D : Digraph (Fin 4), path.IsOrientation D.Adj ∧ ∀ v, outDegree D v = 1 := by
  constructor
  · apply (path.exists_orientation_outDegree_le_iff (fun _ => 1)).mpr
    simp_rw [internal_count]; decide +kernel
  · intro hex
    have h := ((path.exists_orientation_outDegree_eq_iff (fun _ => 1)).mp hex).1
    rw [path_edges] at h
    exact (by decide : ¬((∑ _ : Fin 4, 1) = 3)) h

-- For a complete host the arbitrary induced-edge counts reduce to the triangular numbers
-- in the unsorted Landau score criterion.
private lemma complete_count (V : Type*) [Fintype V] :
    (completeGraph V).edgeSet.ncard = (Fintype.card V).choose 2 := by
  classical
  rw [← Set.fintypeCard_eq_ncard, ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two]

example {n : ℕ} (b : Fin n → ℕ) :
    (∃ D : Digraph (Fin n), (⊤ : SimpleGraph (Fin n)).IsOrientation D.Adj ∧
      ∀ v, outDegree D v = b v) ↔
    (∑ v, b v) = n.choose 2 ∧ ∀ S : Finset (Fin n), S.card.choose 2 ≤ ∑ v ∈ S, b v := by
  rw [exists_orientation_outDegree_eq_iff]
  simp only [show (⊤ : SimpleGraph (Fin n)) = completeGraph (Fin n) from rfl, induce_top]
  have card (S : Finset (Fin n)) : Fintype.card (S : Set (Fin n)) = S.card := by
    rw [← Set.toFinset_card, toFinset_coe]
  simp only [complete_count, card, Fintype.card_fin]
