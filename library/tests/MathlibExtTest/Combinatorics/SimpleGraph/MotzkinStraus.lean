/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.MotzkinStraus
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open SimpleGraph Convexity Finset Matrix

-- The three-vertex path has a full-support maximizer, even though it is not a clique.
-- Thus the existence of a clique-supported maximizer is not a claim about every maximizer.
private noncomputable def pathLaw : StdSimplex ℝ (Fin 3) :=
  StdSimplex.ofWeights ![1/4, 1/2, 1/4] (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_succ])

private lemma path_value : (pathGraph 3).simplexEdgeMass pathLaw = 1/4 := by
  classical
  norm_num [simplexEdgeMass, dotProduct, mulVec, adjMatrix_apply, pathLaw, Fin.sum_univ_succ,
    pathGraph_adj]

example : (∀ i, 0 < pathLaw.weights i) ∧ (pathGraph 3).simplexEdgeMass pathLaw = 1/4 ∧
    ∀ q, (pathGraph 3).simplexEdgeMass q ≤ (pathGraph 3).simplexEdgeMass pathLaw := by
  refine ⟨fun i => ?_, path_value, fun q => ?_⟩
  · fin_cases i <;> norm_num [pathLaw]
  · have h := (pathGraph 3).isGreatest_simplexEdgeMass.2 (Set.mem_range_self q)
    have hc := (pathGraph 3).cliqueNum_le_chromaticNumber
    rw [chromaticNumber_pathGraph 3 (by decide)] at hc
    have hc' : (pathGraph 3).cliqueNum ≤ 2 := by exact_mod_cast hc
    have hpos := (pathGraph 3).cliqueNum_ne_zero_of_finite.pos
    rw [path_value]
    rcases (show (pathGraph 3).cliqueNum = 1 ∨ (pathGraph 3).cliqueNum = 2 by omega) with he | he <;>
      norm_num [he] at h <;> linarith

-- An edgeless graph has maximum edge mass zero, but its independence minimum detects
-- the number of vertices. On four vertices the latter is 1/8, not zero or 1/4.
example : let G := (⊥ : SimpleGraph (Fin 4))
    IsGreatest (Set.range G.simplexEdgeMass) 0 ∧
    IsLeast (Set.range fun q : StdSimplex ℝ (Fin 4) =>
      (∑ i, q.weights i ^ 2) / 2 + G.simplexEdgeMass q) (1/8) := by
  intro G
  have h := G.isGreatest_simplexEdgeMass
  have h' := G.isLeast_half_sq_add_simplexEdgeMass
  have hi : G.indepNum = 4 := by rw [← cliqueNum_compl]; simp [G, cliqueNum_top]
  constructor
  · simpa [G, cliqueNum_bot] using h
  · norm_num [hi] at h'; exact h'

-- Uniform weights recover the edge-density bound in terms of the graph's clique number.
open Classical in
example {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    2 * (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ)^2 * (1 - (G.cliqueNum : ℝ)⁻¹) := by
  classical
  let n := (Fintype.card V : ℝ)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := V)
  let u : StdSimplex ℝ V := StdSimplex.barycenter
  have val : G.simplexEdgeMass u = (G.edgeFinset.card : ℝ) / n^2 := by
    simp only [simplexEdgeMass, dotProduct, adjMatrix_mulVec_apply, u,
      StdSimplex.weights_barycenter_apply, sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]
    have hd : ∑ i, (G.degree i : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    simp only [← mul_sum, ← sum_mul, hd]
    ring
  have h := G.isGreatest_simplexEdgeMass.2 (Set.mem_range_self u)
  rw [val] at h
  have := (div_le_iff₀ (sq_pos_of_pos hn)).mp h
  linarith

-- The public API identifies the maximizing distribution, not just the optimal value.
example {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (S : Finset V)
    (hS : G.IsMaximumClique S) (hs : S.Nonempty) (p : StdSimplex ℝ V) :
    G.simplexEdgeMass p ≤ G.simplexEdgeMass (StdSimplex.subBarycenter S hs) := by
  rw [G.simplexEdgeMass_subBarycenter S hS.isClique hs, G.maximumClique_card_eq_cliqueNum S hS]
  exact G.isGreatest_simplexEdgeMass.2 (Set.mem_range_self p)
