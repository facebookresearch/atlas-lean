/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.MinDegreePathsCycles

open SimpleGraph

example : (⊥ : SimpleGraph (Fin 0)).edgesPerVertex = 0 := by simp [edgesPerVertex]

-- A single edge has ratio one half, not one (its average degree).
open Classical in
example : ∃ H : (⊤ : SimpleGraph (Fin 2)).Subgraph,
    1 / 2 ≤ H.coe.edgesPerVertex ∧ H.coe.edgesPerVertex < H.coe.minDegree := by
  have he : (⊤ : SimpleGraph (Fin 2)).edgeSet.Nonempty :=
    ⟨s(0, 1), by decide⟩
  obtain ⟨H, hδ, hε⟩ := exists_subgraph_edgesPerVertex_lt_minDegree _ he
  have hr : (⊤ : SimpleGraph (Fin 2)).edgesPerVertex = 1 / 2 := by
    rw [edgesPerVertex, Nat.card_eq_fintype_card, ← edgeFinset_card,
      card_edgeFinset_top_eq_card_choose_two]
    simp
  exact ⟨H, hr ▸ hε, hδ⟩

-- The zero-length path needs a vertex, but not an edge.
example : ∃ (u v : Fin 1) (p : (⊥ : SimpleGraph (Fin 1)).Walk u v), p.IsPath ∧ p.length = 0 := by
  have h := ((⊥ : SimpleGraph (Fin 1)).exists_path_and_cycle_of_minDegree).1
  rwa [minDegree_bot_eq_zero] at h

-- The triangle attains the cycle bound at the threshold δ = 2.
example : ∃ (u : Fin 3) (c : (⊤ : SimpleGraph (Fin 3)).Walk u u), c.IsCycle ∧ 3 ≤ c.length := by
  have h := ((⊤ : SimpleGraph (Fin 3)).exists_path_and_cycle_of_minDegree).2
  simpa [minDegree_top] using h (by simp [minDegree_top])
