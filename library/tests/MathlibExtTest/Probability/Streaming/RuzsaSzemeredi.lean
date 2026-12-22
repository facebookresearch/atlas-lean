/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Streaming.RuzsaSzemeredi
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Set.Card.Arithmetic

open SimpleGraph

variable {V : Type*} {H : SimpleGraph V} {r t : ℕ}

example : ¬ H.IsRuzsaSzemeredi 0 t := fun h ↦ (lt_irrefl 0) h.1
example : ¬ H.IsRuzsaSzemeredi r 0 := fun h ↦ (lt_irrefl 0) h.2.1

-- The parts must cover all edges without counting any edge twice.
example (h : H.IsRuzsaSzemeredi r t) : H.edgeSet.encard = ↑(t * r) := by
  obtain ⟨_, _, M, hM, hd, hcover⟩ := h
  rw [← hcover, Set.encard_iUnion_of_finite (s := fun i ↦ (M i).edgeSet) hd]
  simp [finsum_eq_sum_of_fintype, fun i ↦ (hM i).2.2, nsmul_eq_mul]

-- Each edge belongs to an induced matching on exactly 2r vertices, even with infinitely
-- many isolated vertices in the ambient graph.
example (h : H.IsRuzsaSzemeredi r t) {e : Sym2 V} (he : e ∈ H.edgeSet) :
    ∃ M : H.Subgraph, e ∈ M.edgeSet ∧ M.IsMatching ∧ M.IsInduced ∧ M.verts.encard = ↑(2 * r) := by
  obtain ⟨_, _, M, hM, _, hcover⟩ := h
  rw [← hcover] at he
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp he
  obtain ⟨hm, hind, hs⟩ := hM i
  refine ⟨M i, hi, hm, hind, ?_⟩
  have hf : (M i).edgeSet.Finite := Set.encard_ne_top_iff.mp (by simp [hs])
  have hd : (M i).edgeSet.PairwiseDisjoint (fun f ↦ (f : Set V)) := by
    intro f hmem g hg hne
    refine Set.disjoint_left.mpr ?_
    rintro v ⟨a, rfl⟩ ⟨b, rfl⟩
    exact hne (Sym2.congr_right.mpr (hm.eq_of_adj_left hmem hg))
  have htwo : ∀ f ∈ (M i).edgeSet, (f : Set V).encard = 2 := by
    rintro ⟨a, b⟩ hab
    change (M i).Adj a b at hab
    change (s(a, b) : Set V).encard = 2
    rw [Sym2.coe_mk, Set.encard_pair hab.adj_sub.ne]
  rw [hm.verts_eq_biUnion_edgeSet, hf.encard_biUnion hd, finsum_mem_congr rfl htwo,
    finsum_mem_eq_finite_toFinset_sum _ hf, Finset.sum_const, nsmul_eq_mul,
    ← hf.encard_eq_coe_toFinset_card, hs, mul_comm]
  simp

-- The parts of a star may all use its center.
example (ht : 0 < t) : (starGraph (none : Option (Fin t))).IsRuzsaSzemeredi 1 t := by
  have h (i : Fin t) : (starGraph none).Adj none (some i) := by simp
  refine ⟨by decide, ht, fun i ↦ (starGraph none).subgraphOfAdj (h i), ?_, ?_, ?_⟩
  · intro i
    refine ⟨Subgraph.IsMatching.subgraphOfAdj (h i), ?_, by simp⟩
    exact (Subgraph.isInduced_iff_exists_eq_induce_top _).mpr
      ⟨_, Subgraph.subgraphOfAdj_eq_induce (h i)⟩
  · intro i j hij
    simp [hij]
  · ext ⟨x, y⟩
    cases x <;> cases y <;> simp

-- Two independent edges in the complete graph on four vertices are never induced.
example : ¬ (⊤ : SimpleGraph (Fin 4)).IsRuzsaSzemeredi 2 3 := by
  rintro ⟨_, _, M, hM, _, _⟩
  obtain ⟨hm, hi, hs⟩ := hM 0
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, hne, he⟩ := Set.encard_eq_two.mp (by simpa using hs)
  have hab : (M 0).Adj a b := Subgraph.mem_edgeSet.mp (by rw [he]; simp)
  have hcd : (M 0).Adj c d := Subgraph.mem_edgeSet.mp (by rw [he]; simp)
  apply hne
  by_cases hac : a = c
  · subst c
    rw [hm.eq_of_adj_left hab hcd]
  · have hac' := hi hab.fst_mem hcd.fst_mem hac
    rw [hm.eq_of_adj_left hab hac', hm.eq_of_adj_right hac' hcd.symm]
    exact Sym2.eq_swap
