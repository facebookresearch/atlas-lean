/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.DeleteEdgeDistance
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FinCases

/-!
# Tests for bridges, first steps and deleting an edge

* The path on three vertices is connected, so it has at most two bridges.
* In the triangle, the complete graph on three vertices, every vertex `w ≠ u` is its own first
  step from `u`, the distances are at most `1`, and the edge `01` is not a bridge, since the walk
  `0, 2, 1` avoids it. Deleting it raises the distances from `0` by at most `2`.
-/

open SimpleGraph Finset

namespace MathlibExtTest.Combinatorics.SimpleGraph.DeleteEdgeDistance

example : {e | e ∈ (pathGraph 3).edgeSet ∧ (pathGraph 3).IsBridge e}.ncard + 1 ≤ 3 := by
  have h := (connected_pathGraph_add_one 2).ncard_isBridge_add_one_le
  simpa using h

theorem top_firstStep (u : Fin 3) :
    ∀ w, w ≠ u → (⊤ : SimpleGraph (Fin 3)).Adj u w ∧
      (⊤ : SimpleGraph (Fin 3)).dist w w + 1 = (⊤ : SimpleGraph (Fin 3)).dist u w := by
  intro w hw
  refine ⟨(top_adj u w).mpr (Ne.symm hw), ?_⟩
  rw [dist_self, dist_top_of_ne (Ne.symm hw)]

example : ∃ f : Fin 3 → Fin 3, ∀ w, w ≠ 0 → (⊤ : SimpleGraph (Fin 3)).Adj 0 (f w) ∧
    (⊤ : SimpleGraph (Fin 3)).dist (f w) w + 1 = (⊤ : SimpleGraph (Fin 3)).dist 0 w :=
  connected_top.exists_adj_dist_add_one 0

theorem top_edist_le (x y : Fin 3) : (⊤ : SimpleGraph (Fin 3)).edist x y ≤ (1 : ℕ) := by
  rw [edist_top]
  split_ifs <;> simp

theorem not_isBridge_top : ¬ (⊤ : SimpleGraph (Fin 3)).IsBridge s(0, 1) := by
  rw [isBridge_iff, not_not]
  have h02 : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(0, 1)}).Adj 0 2 := by
    rw [deleteEdges_adj, Set.mem_singleton_iff]
    exact ⟨by simp, by decide⟩
  have h21 : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(0, 1)}).Adj 2 1 := by
    rw [deleteEdges_adj, Set.mem_singleton_iff]
    exact ⟨by simp, by decide⟩
  exact h02.reachable.trans h21.reachable

example : ∑ w, ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(0, 1)}).edist 0 w ≤
    ∑ w, (⊤ : SimpleGraph (Fin 3)).edist 0 w + 2 * (1 : ℕ) *
      (univ.filter fun w : Fin 3 => w ≠ 0 ∧ w = 1).card :=
  sum_edist_deleteEdges_le (f := id) connected_top top_edist_le ((top_adj 0 1).mpr (by decide))
    not_isBridge_top (top_firstStep 0)

end MathlibExtTest.Combinatorics.SimpleGraph.DeleteEdgeDistance
