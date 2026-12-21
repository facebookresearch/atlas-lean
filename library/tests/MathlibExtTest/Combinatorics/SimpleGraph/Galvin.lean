/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.Galvin
import MathlibExtTest.GraphTheory.ChromaticIndex

open SimpleGraph MathlibExtTest.GraphTheory.ChromaticIndex
open MathlibExt.GraphTheory.ChromaticIndexWanted (chromaticIndex)

-- The two parallel edge identities share both ends, but their ordinary colors differ.
private def edgeColors : twoParallel.lineGraph.Coloring (Fin 2) :=
  Coloring.mk (fun e => if e then 1 else 0) fun {e f} h => by
    have hne := h.ne
    cases e <;> cases f <;> simp_all

private lemma parts : twoParallel.underlying.IsBipartiteWith {false} {true} where
  disjoint := by simp
  mem_of_adj := by
    intro x y h
    have hne := h.ne
    cases x <;> cases y <;> simp_all

-- There is one arc in each direction, not an orientation of just one simple line edge.
example : let D := twoParallel.galvinDigraph {false} {true} edgeColors
    D.Adj false true ∧ D.Adj true false ∧ D.IsKernelPerfect := by
  refine ⟨⟨false, ?_, ?_, Or.inl ⟨rfl, by decide⟩⟩, ⟨true, ?_, ?_, Or.inr ⟨rfl, by decide⟩⟩,
    twoParallel.galvinDigraph_kernelPerfect parts edgeColors⟩ <;>
    simp [EdgeIndexedMultigraph.Inc, twoParallel]

-- Counting incident edges with multiplicity, the maximum degree and both indices are two.
private lemma two_degree : twoParallel.maxDegree = 2 := by
  have hd (v : Bool) : twoParallel.degree v = 2 := by
    have he : {e | twoParallel.Inc v e} = (Set.univ : Set Bool) := by
      ext; cases v <;> simp [EdgeIndexedMultigraph.Inc, twoParallel]
    rw [twoParallel.degree_eq_ncard_inc, he]
    simp
  simp [EdgeIndexedMultigraph.maxDegree, hd]

example : twoParallel.lineGraph.IsChoiceNumber 2 ∧ chromaticIndex twoParallel = 2 := by
  obtain ⟨h, hχ⟩ := twoParallel.galvin parts.isBipartite
  exact ⟨hχ.trans two_degree ▸ h, hχ.trans two_degree⟩

-- Independent lists on parallel edges: the second is not required to match the first.
example (L : Bool → Finset ℕ) (hL : ∀ e, 2 ≤ (L e).card) :
    ∃ c : Bool → ℕ, c false ≠ c true ∧ ∀ e, c e ∈ L e := by
  obtain ⟨h, hχ⟩ := twoParallel.galvin parts.isBipartite
  obtain ⟨c, hc⟩ := h.1 ℕ L (fun e => hχ.trans two_degree ▸ hL e)
  refine ⟨c, c.valid (twoParallel.lineGraph_adj.mpr ⟨Bool.false_ne_true, false, ?_, ?_⟩), hc⟩ <;>
    simp [EdgeIndexedMultigraph.Inc, twoParallel]

-- The convention at zero agrees with the existing ordinary index, even for an empty palette.
example : noEdges.lineGraph.IsChoiceNumber 0 := by
  have h : noEdges.underlying.IsBipartite := ⟨Coloring.mk (fun _ => 0) fun h => (h.ne rfl).elim⟩
  simpa only [chromaticIndex_noEdges] using (noEdges.galvin h).1
