/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.SeidelTwoGraph
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Tactic.NormNum

open SimpleGraph Finset

-- The quotient map sends a graph to its actual odd triples, not merely to an abstract
-- two-graph. Switching its root neighborhood exhibits the unique isolated-root representative.
example {V : Type*} (G : SimpleGraph V) (p : V) :
    ((seidelTwoGraphEquiv V) (Quotient.mk _ G)).val = G.oddTriples ∧
    ∀ H : SimpleGraph V, H.IsIsolated p ∧ H.oddTriples = G.oddTriples ↔
      H = G.seidelSwitch (G.neighborSet p) := by
  refine ⟨rfl, ?_⟩
  have iso : (G.seidelSwitch (G.neighborSet p)).IsIsolated p := by
    intro x; simp [seidelSwitch]
  have eq := (oddTriples_eq_iff_seidelSwitch G _).mpr ⟨G.neighborSet p, rfl⟩
  have h := ((isTwoGraph_iff_exists_oddTriples _).mpr ⟨G, rfl⟩).existsUnique_isolated_realization p
  intro H; exact ⟨fun hf => h.unique hf ⟨iso, eq.symm⟩, fun he => he ▸ ⟨iso, eq.symm⟩⟩

-- An arbitrary family of triples need not be realizable. A single distinguished face of a
-- four-set violates the even-parity law.
example : ¬∃ G : SimpleGraph (Fin 4), G.oddTriples = {({1, 2, 3} : Finset (Fin 4))} := by
  intro hex
  have law := ((isTwoGraph_iff_exists_oddTriples _).mpr hex).2 0 1 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [Set.mem_singleton_iff] at law
  norm_num [Finset.ext_iff, Fin.forall_fin_succ] at law


-- Relabelling can change the switching class on a fixed vertex set. Edges 01 and 02 are
-- isomorphic single-edge graphs, but their triples on {0,1,3} have different parity.
private lemma singleEdge_mem {V : Type*} (u v : V) (h : u ≠ v) (s : Finset V) :
    s ∈ (edge u v).oddTriples ↔ s.card = 3 ∧ u ∈ s ∧ v ∈ s := by
  classical
  simp only [oddTriples, Set.mem_ofPred_eq, edgeSet_edge_of_ne h, Set.mem_singleton_iff,
    Finset.filter_eq']
  by_cases hu : u ∈ s <;> by_cases hv : v ∈ s <;> simp [hu, hv]

example : ¬∃ U : Set (Fin 4), (edge 0 1).seidelSwitch U = edge 0 2 := by
  rw [← oddTriples_eq_iff_seidelSwitch]
  intro he
  let s : Finset (Fin 4) := {0,1,3}
  have h : s ∈ (edge 0 1).oddTriples := (singleEdge_mem _ _ (by decide) s).mpr (by decide)
  rw [he] at h
  exact (by decide : ¬ (2 : Fin 4) ∈ s) ((singleEdge_mem _ _ (by decide) s).mp h).2.2
