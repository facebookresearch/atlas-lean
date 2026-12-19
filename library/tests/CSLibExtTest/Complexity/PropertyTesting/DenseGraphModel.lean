/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.PropertyTesting.DenseGraphModel
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CSLibExtTest.PropertyTesting.DenseGraph

open Cslib.PropertyTesting.DenseGraph StatMech.OSSS

/-- The property of all graphs. -/
def allGraphs : GraphProperty where
  graphs _ := Set.univ
  iso_mem _ _ := Set.mem_univ _

/-- The property with no graphs. -/
def noGraphs : GraphProperty where
  graphs _ := ∅
  iso_mem _ h := h

/-- The property of edgeless graphs. -/
def edgeless : GraphProperty where
  graphs _ := {⊥}
  iso_mem := by
    rintro n G H ⟨e⟩ hG
    rw [Set.mem_singleton_iff] at hG ⊢
    subst hG
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    intro h
    simpa using (e.symm.map_adj_iff (v := u) (w := v)).mpr h

/-- Triangle-free graphs form a graph property. -/
def triangleFree : GraphProperty where
  graphs _ := {G | G.CliqueFree 3}
  iso_mem := fun ⟨e⟩ hG => SimpleGraph.CliqueFree.comap e.isContained' hG

-- The edit distance of a graph to itself is `0`.
example {n : ℕ} (G : SimpleGraph (Fin n)) : editDist G G = 0 := by
  simp [editDist]

-- The edit distance of the empty and complete graphs on three vertices is `3`.
example : editDist (⊥ : SimpleGraph (Fin 3)) ⊤ = 3 := by
  classical
  rw [editDist, SimpleGraph.edgeSet_bot, ← Set.bot_eq_empty, bot_symmDiff,
    ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  rfl

-- The threshold is strict: the complete graph on two vertices is at edit distance `1` from the
-- edgeless graph, which equals `ε n ^ 2` for `ε = 1 / 4` and `n = 2`, so it is not `1 / 4`-far
-- from the edgeless property. Counting ordered pairs would give distance `2` and make it far.
example : editDist (⊤ : SimpleGraph (Fin 2)) ⊥ = 1 := by
  classical
  rw [editDist, SimpleGraph.edgeSet_bot, ← Set.bot_eq_empty, symmDiff_bot,
    ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  rfl

example : ¬ IsFar edgeless (1 / 4) (⊤ : SimpleGraph (Fin 2)) := by
  classical
  intro h
  have := h ⊥ rfl
  rw [editDist, SimpleGraph.edgeSet_bot, ← Set.bot_eq_empty, symmDiff_bot,
    ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at this
  norm_num at this

-- When the property has no graph on `n` vertices, every graph on `n` vertices is far from it.
example (P : GraphProperty) (ε : ℝ) {n : ℕ} (h : P.graphs n = ∅) (G : SimpleGraph (Fin n)) :
    IsFar P ε G := by
  intro H hH
  simp [h] at hH

-- On no vertices, the empty graph is far from a property exactly when the property has no graph
-- on no vertices.
example (P : GraphProperty) (ε : ℝ) (G : SimpleGraph (Fin 0)) :
    IsFar P ε G ↔ P.graphs 0 = ∅ := by
  constructor
  · intro h
    refine Set.eq_empty_of_forall_notMem fun H hH => ?_
    have := h H hH
    have hGH : G = H := Subsingleton.elim _ _
    subst hGH
    simp [editDist] at this
  · intro h H hH
    simp [h] at hH

-- For a negative proximity parameter and at least one vertex, every graph is far.
example (P : GraphProperty) {ε : ℝ} (hε : ε < 0) {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) : IsFar P ε G := by
  intro H _
  have : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have h1 : ε * (n : ℝ) ^ 2 < 0 := mul_neg_of_neg_of_pos hε this
  exact h1.trans_le (Nat.cast_nonneg _)

-- A graph of the property is not far from it for a nonnegative proximity parameter.
example (P : GraphProperty) {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G ∈ P.graphs n) : ¬ IsFar P ε G := by
  intro h
  have := h G hG
  simp [editDist] at this
  nlinarith [sq_nonneg (n : ℝ)]

-- The adjacency oracle answers `true` exactly on edges, and `false` on a pair `{u, u}`.
example {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    adjOracle G s(u, v) = true ↔ G.Adj u v := by
  simp [adjOracle]

example {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) : adjOracle G s(u, u) = false := by
  simp [adjOracle]

-- The algorithm that accepts without querying is a one-sided tester, with no query, for the
-- property of all graphs, which is therefore testable.
example : IsTestable allGraphs := by
  intro ε _
  refine ⟨0, fun n => ⟨PMF.pure (DecisionTree.leaf true), ?_, ?_, ?_⟩⟩
  · intro t ht
    rw [PMF.support_pure, Set.mem_singleton_iff] at ht
    subst ht
    rfl
  · intro G _
    rw [PMF.toOuterMeasure_pure_apply]
    simp [DecisionTree.eval]
  · intro G hG
    have := hG G (Set.mem_univ _)
    simp only [editDist, symmDiff_self, Set.bot_eq_empty, Set.ncard_empty, Nat.cast_zero] at this
    nlinarith [sq_nonneg (n : ℝ)]

-- The algorithm that rejects without querying is a one-sided tester for the empty property.
example : IsTestable noGraphs := by
  intro ε _
  refine ⟨0, fun n => ⟨PMF.pure (DecisionTree.leaf false), ?_, ?_, ?_⟩⟩
  · intro t ht
    rw [PMF.support_pure, Set.mem_singleton_iff] at ht
    subst ht
    rfl
  · intro G hG
    exact absurd hG (Set.notMem_empty G)
  · intro G _
    rw [PMF.toOuterMeasure_pure_apply]
    simp only [DecisionTree.eval, Set.mem_ofPred_eq, ite_true]
    exact ENNReal.div_le_of_le_mul (by norm_num)

-- A tester that makes no query rejects every graph with the same probability, so the always
-- accepting algorithm is not a tester for triangle-freeness on three vertices with a small
-- proximity parameter: the complete graph is far from triangle-free there.
example : ¬ IsOneSidedTester triangleFree 3 (1 / 100) 0
    (PMF.pure (DecisionTree.leaf true)) := by
  intro h
  have hfar : IsFar triangleFree (1 / 100) (⊤ : SimpleGraph (Fin 3)) := by
    intro H hH
    have hne : H ≠ ⊤ := by
      rintro rfl
      exact (SimpleGraph.not_cliqueFree_iff_top_isContained 3).mpr
        (SimpleGraph.IsContained.refl _) hH
    have hpos : 0 < editDist (⊤ : SimpleGraph (Fin 3)) H := by
      unfold editDist
      rw [Set.ncard_pos (Set.toFinite _)]
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, ← Set.bot_eq_empty, symmDiff_eq_bot] at hempty
      exact hne (SimpleGraph.edgeSet_injective hempty).symm
    have : (1 : ℝ) ≤ editDist (⊤ : SimpleGraph (Fin 3)) H := by exact_mod_cast hpos
    norm_num
    linarith
  have := h.reject ⊤ hfar
  rw [PMF.toOuterMeasure_pure_apply] at this
  simp [DecisionTree.eval] at this

end CSLibExtTest.PropertyTesting.DenseGraph
