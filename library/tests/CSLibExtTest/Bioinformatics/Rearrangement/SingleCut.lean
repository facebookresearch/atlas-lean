/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Rearrangement.SingleCut
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-! # Tests for single-cut scenario and median counts -/

namespace Cslib.Bioinformatics.Rearrangement.SingleCut.Tests

open MetaMathlibExt.BitstringEncoding (bitEncode)
open MetaMathlibExt.Complexity.NPComplete.DCJMedian (IsGenome)

variable {n : ℕ}

-- Shortest walks exist and there are finitely many of them.
theorem positive (G H : Genome n) : 0 < mpsCount G H := by
  classical
  let _ := Fintype.ofFinite (Genome n)
  obtain ⟨p, hp⟩ := (scaj_connected n).exists_walk_length_eq_dist G H
  exact (Set.ncard_pos (Set.toFinite _)).2 ⟨p, hp⟩

-- The empty scenario counts exactly once.
theorem identity (G : Genome n) : mpsCount G G = 1 := by
  rw [mpsCount, SimpleGraph.dist_self, SimpleGraph.Walk.setOfPred_length_eq_zero,
    Set.ncard_singleton]

-- A two-gene genome with one adjacency if the chosen extremities are distinct.
def single (a b : Fin (2 * 2)) : Genome 2 := by
  refine ⟨SimpleGraph.edge a b, fun v x y hx hy => ?_⟩
  simp only [SimpleGraph.edge_adj] at hx hy
  grind

-- Changing the partner of 0 from 1 to 2 takes one SCaJ but not one SCoJ.
theorem exchange :
    (scaj 2).Adj (single 0 1) (single 0 2) ∧ ¬ (scoj 2).Adj (single 0 1) (single 0 2) := by
  have h₁ : (single 0 1).val.Adj 0 1 := by simp [single, SimpleGraph.edge_adj]
  have h₂ : (single 0 2).val.Adj 0 2 := by simp [single, SimpleGraph.edge_adj]
  have h₁₂ : ¬ (single 0 1).val.Adj 0 2 := by simp [single, SimpleGraph.edge_adj]
  have h₂₁ : ¬ (single 0 2).val.Adj 0 1 := by simp [single, SimpleGraph.edge_adj]
  have hne : single 0 1 ≠ single 0 2 := fun h => h₂₁ (h ▸ h₁)
  constructor
  · refine Or.inr ⟨hne, Or.inl ⟨0, 1, 2, h₁, ?_, ?_⟩⟩
    · simp [single, SimpleGraph.edge_adj]
    · have h : (single 0 1).val.deleteEdges {s(0, 1)} = ⊥ := by
        rw [SimpleGraph.deleteEdges_eq_bot, single, SimpleGraph.edgeSet_edge]
        exact Set.sdiff_subset
      rw [h, bot_sup_eq]
      rfl
  · rintro ⟨_, ⟨a, b, _, h⟩ | ⟨a, b, _, h⟩⟩
    · rw [h] at h₂
      exact h₁₂ (SimpleGraph.deleteEdges_adj.mp h₂).1
    · rw [h] at h₁
      exact h₂₁ (SimpleGraph.deleteEdges_adj.mp h₁).1

-- In a two-against-two tie at distance one, both endpoints and no others are medians.
theorem tie (G H : Genome n) (h : (scoj n).Adj G H) : medianCount [G, H, G, H] = 2 := by
  have hd := SimpleGraph.dist_eq_one_iff_adj.mpr h
  have hd' := SimpleGraph.dist_eq_one_iff_adj.mpr h.symm
  have hz (X Y : Genome n) : (scoj n).dist X Y = 0 ↔ X = Y :=
    (scoj_connected n).dist_eq_zero_iff
  refine Set.ncard_eq_two.mpr ⟨G, H, h.ne, ?_⟩
  ext M
  simp only [Set.mem_ofPred_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hm
    have hle := hm H
    rw [SimpleGraph.dist_self] at hle
    by_cases hgm : (scoj n).dist G M = 0
    · exact Or.inl ((hz G M).mp hgm).symm
    · exact Or.inr ((hz H M).mp (by omega)).symm
  · have hpos (X : Genome n) : 1 ≤ (scoj n).dist G X + (scoj n).dist H X := by
      by_cases hg : (scoj n).dist G X = 0
      · rw [← (hz G X).mp hg, hd']
        omega
      · omega
    rintro (rfl | rfl) X <;> rw [SimpleGraph.dist_self] <;> have := hpos X <;> omega

-- Empty adjacency lists include every gene as a linear singleton.
theorem emptyLists (n : ℕ) :
    ∃ G : Genome n, readGenome n [] = some G ∧ G.val = ⊥ := by
  have hb : Complexity.Karp.edgeGraph (2 * n) [] = ⊥ := by
    ext
    simp [Complexity.Karp.edgeGraph]
  simp [readGenome, hb, IsGenome]

-- The same encoded pair is admissible for Pairwise Rearrangement, not for #Median.
theorem arity :
    let x := bitEncode ([true], ([[], []] : List (List (ℕ × ℕ))))
    pairwiseRearrangement x = 1 ∧ countMedians x = 0 := by
  obtain ⟨G, hG, -⟩ := emptyLists 1
  simp [pairwiseRearrangement, countMedians, decodeGenomes, guard, hG, identity]

-- Two circular and two linear copies of a one-gene genome.
theorem encodedTie :
    countMedians (bitEncode ([true], [[(0, 1)], [], [(0, 1)], []])) = 2 := by
  obtain ⟨G, hG, he⟩ := emptyLists 1
  have hadj : Complexity.Karp.edgeGraph (2 * 1) [(0, 1)] = SimpleGraph.edge 0 1 := by
    ext u v
    simp only [Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, List.mem_singleton,
      Prod.mk.injEq, SimpleGraph.edge_adj]
    decide +revert
  have hg : IsGenome (Complexity.Karp.edgeGraph (2 * 1) [(0, 1)]) := by
    rw [hadj]
    simp only [IsGenome, SimpleGraph.edge_adj]
    grind
  let H : Genome 1 := ⟨_, hg⟩
  have hH : readGenome 1 [(0, 1)] = some H := by simp [readGenome, hg, H]
  have h01 : H.val.Adj 0 1 := by simp [H, hadj, SimpleGraph.edge_adj]
  have hstep : (scoj 1).Adj H G := by
    refine ⟨?_, Or.inl ⟨0, 1, h01, ?_⟩⟩
    · rintro rfl
      rw [he] at h01
      exact h01.elim
    · rw [he, eq_comm, SimpleGraph.deleteEdges_eq_bot, show H.val = _ from hadj,
        SimpleGraph.edgeSet_edge]
      exact Set.sdiff_subset
  simp [countMedians, decodeGenomes, guard, hG, hH, tie H G hstep]

theorem invalid :
    readGenome 1 [(0, 1), (0, 1)] = none ∧ readGenome 1 [(0, 2)] = none ∧
    decodeGenomes (bitEncode ([false], ([] : List (List (ℕ × ℕ))))) = none := by
  simp [readGenome, decodeGenomes, guard]

end Cslib.Bioinformatics.Rearrangement.SingleCut.Tests
