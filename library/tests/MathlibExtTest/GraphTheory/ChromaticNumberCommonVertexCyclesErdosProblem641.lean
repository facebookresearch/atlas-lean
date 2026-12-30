/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.ChromaticNumberCommonVertexCyclesErdosProblem641
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Fin.VecNotation

/-! # Tests for edge-disjoint cycles on a common vertex set -/

namespace MathlibExtTest.GraphTheory.ChromaticNumberCommonVertexCyclesErdosProblem641

open MathlibExt.GraphTheory.ChromaticNumberCommonVertexCyclesErdosProblem641Wanted

-- Whatever the bounds `f k` are, some graph reaches one of them without having the cycles.
example (f : ℕ → ℕ) : ∃ k ≥ 1, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    (f k : ℕ∞) ≤ G.chromaticNumber ∧ ¬ HasEdgeDisjointCyclesOnCommonVertices G k := by
  by_contra! h
  exact chromaticForcesCommonVertexCycles_refuted ⟨f, h⟩

-- The edges of the complete graph on five vertices split into two cycles through all vertices.
example : HasEdgeDisjointCyclesOnCommonVertices (⊤ : SimpleGraph (Fin 5)) 2 := by
  let c : (⊤ : SimpleGraph (Fin 5)).Walk 0 0 :=
    .cons (v := 1) (by decide) <| .cons (v := 2) (by decide) <| .cons (v := 3) (by decide) <|
      .cons (v := 4) (by decide) <| .cons (by decide) .nil
  let d : (⊤ : SimpleGraph (Fin 5)).Walk 0 0 :=
    .cons (v := 2) (by decide) <| .cons (v := 4) (by decide) <| .cons (v := 1) (by decide) <|
      .cons (v := 3) (by decide) <| .cons (by decide) .nil
  have hc : c.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
    exact ⟨by decide, by simp [c], by decide⟩
  have hd : d.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
    exact ⟨by decide, by simp [d], by decide⟩
  have hcd : ∀ e ∈ c.edges, e ∉ d.edges := by decide
  refine ⟨Set.univ, fun _ => 0, ![c, d], Fin.forall_fin_two.mpr ⟨⟨hc, ?_⟩, hd, ?_⟩, ?_⟩
  · exact Set.eq_univ_of_forall (by decide : ∀ x, x ∈ c.support)
  · exact Set.eq_univ_of_forall (by decide : ∀ x, x ∈ d.support)
  · simp only [Fin.forall_fin_two]
    exact ⟨⟨fun h => (h rfl).elim, fun _ => hcd⟩, fun _ e he he' => hcd e he' he,
      fun h => (h rfl).elim⟩

-- Two edge-disjoint cycles need four edges at a common vertex.
example : ¬ HasEdgeDisjointCyclesOnCommonVertices (⊤ : SimpleGraph (Fin 4)) 2 := by
  rintro ⟨S, v, w, hw, hdisj⟩
  let N (i : Fin 2) : Set (Fin 4) := (w i).toSubgraph.neighborSet (v 0)
  have hN (i : Fin 2) : (N i).ncard = 2 := by
    refine (hw i).1.ncard_neighborSet_toSubgraph_eq_two ?_
    have h0 : v 0 ∈ S := (hw 0).2 ▸ (w 0).start_mem_support
    rwa [← (hw i).2] at h0
  have hdisj' : Disjoint (N 0) (N 1) :=
    Set.disjoint_left.mpr fun y hy hy' => hdisj 0 1 (by decide) s(v 0, y)
      (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hy)
      (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hy')
  have hsub (i : Fin 2) : N i ⊆ {v 0}ᶜ := fun y hy => ((w i).toSubgraph.adj_sub hy).ne'
  have hle := Set.ncard_le_ncard (Set.union_subset (hsub 0) (hsub 1))
  rw [Set.ncard_union_eq hdisj', hN, hN, Set.ncard_compl] at hle
  simp at hle

-- A graph without cycles has none for `k = 1`; for `k = 0` nothing is asked.
example : ¬ HasEdgeDisjointCyclesOnCommonVertices (⊥ : SimpleGraph (Fin 3)) 1 :=
  fun ⟨_, _, w, hw, _⟩ => SimpleGraph.isAcyclic_bot (w 0) (hw 0).1

example : HasEdgeDisjointCyclesOnCommonVertices (⊥ : SimpleGraph (Fin 3)) 0 :=
  ⟨∅, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

end MathlibExtTest.GraphTheory.ChromaticNumberCommonVertexCyclesErdosProblem641
