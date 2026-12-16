/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.IncidentChords
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Operations

/-! # A bipartite extremal construction and the effect of a single added edge -/

namespace MathlibExtTest.IncidentChords
open SimpleGraph Finset
open MathlibExt.GraphTheory.CycleIncidentChordsErdosProblem767Wanted

private abbrev V := Fin 3 ⊕ Fin 7
private abbrev left (i : Fin 3) : V := .inl i
private abbrev right (i : Fin 7) : V := .inr i
private abbrev base := completeBipartiteGraph (Fin 3) (Fin 7)
private abbrev enlarged := base ⊔ SimpleGraph.edge (right 0) (right 1)

example : base.edgeSet.ncard = 21 ∧ ¬ HasCycleWithIncidentChords base 2 := by
  refine ⟨?_, completeBipartiteGraph_avoids_incidentChords (by decide)⟩
  simp [Set.ncard_def, encard_edgeSet_completeBipartiteGraph, ENat.card_eq_coe_fintype_card]

private lemma cross (i : Fin 3) (j : Fin 7) : enlarged.Adj (left i) (right j) :=
  Or.inl (by simp [completeBipartiteGraph_adj])

-- The alternating path across the two parts closes through the new edge in the larger part.
private def witness : enlarged.Walk (right 0) (right 0) :=
  .cons (cross 0 0).symm <| .cons (cross 0 2) <| .cons (cross 1 2).symm <| .cons (cross 1 3) <|
    .cons (cross 2 3).symm <| .cons (cross 2 1) <|
    .cons (show enlarged.Adj (right 1) (right 0) from Or.inr (by simp [SimpleGraph.edge_adj])) .nil

-- Both claimed chords are genuine non-rim edges incident to right 0 on this very cycle.
example : HasCycleWithIncidentChords enlarged 2 := by
  refine ⟨right 0, witness, Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr
    ⟨Walk.IsPath.mk' (by decide +kernel), by decide +kernel⟩,
    {left 1, left 2}, by decide +kernel, ?_⟩
  intro w hw
  rcases mem_insert.mp hw with rfl | hw
  · exact ⟨(cross 1 0).symm, by decide +kernel, by decide +kernel⟩
  obtain rfl := mem_singleton.mp hw
  exact ⟨(cross 2 0).symm, by decide +kernel, by decide +kernel⟩

example : ∀ᶠ n : ℕ in Filter.atTop, ∃ G : SimpleGraph (Fin n),
    ¬ HasCycleWithIncidentChords G 2 ∧ G.edgeSet.ncard = 3 * n - 9 := by
  filter_upwards [incidentChordsExtremalNumber_holds 2 (by decide)] with n h
  exact h.2

end MathlibExtTest.IncidentChords
