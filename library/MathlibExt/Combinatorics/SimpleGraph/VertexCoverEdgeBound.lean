/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Edge bound for reduced instances of vertex cover -/

@[expose] public section

namespace SimpleGraph

/-- If every vertex of a finite simple graph has degree between `1` and `b` inclusive
and a vertex cover has size at most `b`, the graph has at most `b ^ 2` edges.
The lower bound `_hmin` describes a reduced instance, although the edge count uses
only the upper degree bound.

Source: [M. Cygan et al., *Parameterized Algorithms* (§2.2.1, Lemma 2.3, pp. 21–22,
edge bound)][cygan2015parameterized] (not read; unverified)
-/
theorem card_edgeFinset_le_sq_of_isVertexCover {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : ℕ)
    (_hmin : ∀ v, 1 ≤ G.degree v) (hmax : ∀ v, G.degree v ≤ b)
    (h : ∃ C : Finset V, G.IsVertexCover ↑C ∧ C.card ≤ b) :
    G.edgeFinset.card ≤ b ^ 2 := by
  classical
  obtain ⟨C, hC, hcard⟩ := h
  have cover : G.edgeFinset ⊆ C.biUnion (fun v => G.incidenceFinset v) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ i j =>
      have hij := G.mem_edgeSet.mp (mem_edgeFinset.mp he)
      apply Finset.mem_biUnion.mpr
      rcases hC hij with hi | hj
      · exact ⟨i, hi, mem_incidenceFinset.mpr (G.mk'_mem_incidenceSet_left_iff.mpr hij)⟩
      · exact ⟨j, hj, mem_incidenceFinset.mpr (G.mk'_mem_incidenceSet_right_iff.mpr hij)⟩
  calc
    G.edgeFinset.card ≤ (C.biUnion (fun v => G.incidenceFinset v)).card :=
      Finset.card_le_card cover
    _ ≤ C.card * b := Finset.card_biUnion_le_card_mul _ _ _ fun v _ =>
      (G.card_incidenceFinset_eq_degree v).le.trans (hmax v)
    _ ≤ b ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right b hcard

end SimpleGraph
