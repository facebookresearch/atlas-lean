/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.RFDistancesRearrangements
import Mathlib.Tactic.IntervalCases

/-! Concrete binary trees and a graph edge swap; no move witness is assumed. -/

@[expose] public section

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open Biology.Phylogenetics.PathRearrangement

section GraphSwap

open MetaMathlibExt.Complexity.NPComplete.TBRDistance (TreeData IsPhyloTree graph toTree)
open MetaMathlibExt.Complexity.NPComplete.NNIDistance (IsNNIStep nniSwap)

-- On the internal edge 4–5, exchange the pendant leaves 1 and 2.
private abbrev quartet (swap : Bool) : TreeData :=
  (6, [(0, 4), (1, if swap then 5 else 4), (2, if swap then 4 else 5), (3, 5), (4, 5)],
    [0, 1, 2, 3])

private theorem phylo (swap : Bool) : IsPhyloTree 4 (quartet swap) := by
  have reach (v : Fin 6) : (graph (quartet swap)).Reachable v 4 := by
    have ok : ∀ x : Fin 6, x = 4 ∨ (graph (quartet swap)).Adj x 4 ∨
        (graph (quartet swap)).Adj x 5 ∧ (graph (quartet swap)).Adj 5 4 := by
      cases swap <;> decide
    rcases ok v with rfl | h | ⟨h, h'⟩
    · rfl
    · exact h.reachable
    · exact h.reachable.trans h'.reachable
  refine ⟨by cases swap <;> decide, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨?_, ?_⟩,
    rfl, by change ∀ v ∈ ([0, 1, 2, 3] : List ℕ), v < 6; decide,
    by change ([0, 1, 2, 3] : List ℕ).Nodup; decide,
    by cases swap <;> decide, by cases swap <;> decide⟩
  · exact SimpleGraph.Connected.mk fun u v => (reach u).trans (reach v).symm
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    cases swap <;> decide

example : rfDist 3 (toTree (phylo false)) (toTree (phylo true)) = 2 := by
  apply rfDist_of_isNNIStep
  refine ⟨(4 : Fin 6), (5 : Fin 6), (1 : Fin 6), (2 : Fin 6), ?_, ?_, ?_, ?_,
    (by decide : (1 : Fin 6) ≠ 5), ?_, (by decide : (2 : Fin 6) ≠ 4), ?_⟩
  · exact (by decide : (graph (quartet false)).Adj 4 5)
  · exact (by decide : (graph (quartet false)).degree 4 ≠ 1)
  · exact (by decide : (graph (quartet false)).degree 5 ≠ 1)
  · exact (by decide : (graph (quartet false)).Adj 4 1)
  · exact (by decide : (graph (quartet false)).Adj 5 2)
  let φ : nniSwap (graph (quartet false)) 4 5 1 2 ≃g graph (quartet true) :=
    { Equiv.refl (Fin 6) with
      map_rel_iff' := by
        intro x y
        change (graph (quartet true)).Adj x y ↔ (nniSwap (graph (quartet false)) 4 5 1 2).Adj x y
        simp only [nniSwap, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
          SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
        revert x y
        decide }
  exact ⟨φ, fun _ => rfl⟩

end GraphSwap

private def clusters {k : ℕ} (a : Fin k) (branches : Finset (Finset (Fin k))) :=
  let rest := Finset.univ.erase a
  insert rest (rest.image (fun x => {x}) ∪ branches)

-- The quartet AB|CD becomes AD|BC.
example : ∃ T U : UnrootedBinaryTree (Fin 4), IsEndReconnection T U id 1 ∧ rfDist 0 T U = 2 := by
  obtain ⟨T, hT⟩ := exists_clusterSet_eq (3 : Fin 4) (clusters 3 {{0, 1}})
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨U, hU⟩ := exists_clusterSet_eq (3 : Fin 4) (clusters 3 {{1, 2}})
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  suffices h : IsEndReconnection T U id 1 from ⟨T, U, h, rfDist_nni h 0⟩
  refine ⟨Function.surjective_id, 3, ?_⟩
  rw [hT, hU]
  refine ⟨by decide, fun j hj hk => ?_, ?_, fun j hj hk => ?_⟩
  · interval_cases j <;> decide
  · change ∀ C ∈ _, (∃ i : Fin 4, (∀ x ∈ C, x = i) ∨ (∀ x ∉ C, x = i)) → C ∈ _
    decide
  · interval_cases j <;> first | contradiction | decide

-- Prune a two-leaf cherry, carry it across two edges, and preserve its internal split.
private def cherryBlock (x : Fin 6) : Fin 5 := ⟨x.val - 1, by have := x.isLt; omega⟩

example : ∃ T U : UnrootedBinaryTree (Fin 6),
    IsEndReconnection T U cherryBlock 1 ∧ rfDist 0 T U = 4 := by
  obtain ⟨T, hT⟩ := exists_clusterSet_eq (5 : Fin 6)
    (clusters 5 {{0, 1}, {0, 1, 2}, {0, 1, 2, 3}})
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨U, hU⟩ := exists_clusterSet_eq (5 : Fin 6) (clusters 5 {{0, 1}, {2, 3}, {2, 3, 4}})
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  suffices h : IsEndReconnection T U cherryBlock 1 from
    ⟨T, U, h, rfDist_spr (n := 4) (by decide) h 0⟩
  refine ⟨?_, 5, ?_⟩
  · change ∀ i : Fin 5, ∃ x : Fin 6, cherryBlock x = i
    decide
  rw [hT, hU]
  refine ⟨by decide, fun j hj hk => ?_, ?_, fun j hj hk => ?_⟩
  · interval_cases j <;> decide
  · decide
  · interval_cases j <;> first | contradiction | decide

-- With two blocks on one arm, the TBR count reduces to the SPR count (two for n = 3).
example {X : Type} [Fintype X] [DecidableEq X] {n : ℕ} (hn : 3 ≤ n)
    {T U : UnrootedBinaryTree X} {p : X → Fin (2 + n)} (h : IsEndReconnection T U p 2)
    (a : X) : rfDist a T U = 2 * (n - 2) := by
  rw [rfDist_tbr (by decide) hn h]
  omega

-- Both ends move in a 3-by-3 TBR. The central split 012|345 is common, not counted twice.
example : ∃ T U : UnrootedBinaryTree (Fin 6), IsEndReconnection T U id 3 ∧ rfDist 0 T U = 4 := by
  obtain ⟨T, hT⟩ := exists_clusterSet_eq (5 : Fin 6)
    (clusters 5 {{0, 1}, {0, 1, 2}, {0, 1, 2, 3}})
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨U, hU⟩ := exists_clusterSet_eq (5 : Fin 6) (clusters 5 {{1, 2}, {0, 1, 2}, {3, 4}})
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  suffices h : IsEndReconnection T U id 3 from
    ⟨T, U, h, rfDist_tbr (m := 3) (n := 3) (by decide) (by decide) h 0⟩
  refine ⟨Function.surjective_id, 5, ?_⟩
  rw [hT, hU]
  refine ⟨by decide, fun j hj hk => ?_, ?_, fun j hj hk => ?_⟩
  · interval_cases j <;> decide
  · change ∀ C ∈ _, (∃ i : Fin 6, (∀ x ∈ C, x = i) ∨ (∀ x ∉ C, x = i)) → C ∈ _
    decide
  · interval_cases j <;> first | contradiction | decide
