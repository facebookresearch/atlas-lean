/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.TreeVoronoiHalfShare
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.TreeVoronoi SimpleGraph

namespace MathlibExtTest.GameTheory.TreeVoronoiHalfShare

-- Opposite endpoints on the three-vertex path genuinely split the middle vertex.
example : score (pathGraph 3) 0 2 = 3 / 2 := by
  let G := pathGraph 3
  have h₁ : G.dist 1 0 = 1 := dist_eq_one_iff_adj.mpr (pathGraph_adj.mpr (by decide))
  have h₂ : G.dist 1 2 = 1 := dist_eq_one_iff_adj.mpr (pathGraph_adj.mpr (by decide))
  have h₀₂ : 0 < G.dist 0 2 := (connected_pathGraph_add_one 2).pos_dist_of_ne (by decide)
  have h₂₀ : 0 < G.dist 2 0 := (connected_pathGraph_add_one 2).pos_dist_of_ne (by decide)
  change score G 0 2 = _
  norm_num [score, Fin.sum_univ_three, h₁, h₂, h₀₂, h₂₀.ne']

private abbrev P := pathGraph 4
private lemma mid : P.Adj 1 2 := pathGraph_adj.mpr (by decide)
private lemma middle_score : score P 2 1 = 2 := by
  have h₀₁ : P.dist 0 1 = 1 := dist_eq_one_iff_adj.mpr (pathGraph_adj.mpr (by decide))
  have h₃₂ : P.dist 3 2 = 1 := dist_eq_one_iff_adj.mpr (pathGraph_adj.mpr (by decide))
  have h₀₂ : 1 < P.dist 0 2 := (connected_pathGraph_add_one 3).one_lt_dist_of_ne_of_not_adj
    (by decide) (fun h => (by decide : ¬ ((0 : Fin 4).val + 1 = (2 : Fin 4).val ∨
      (2 : Fin 4).val + 1 = (0 : Fin 4).val)) (pathGraph_adj.mp h))
  have h₃₁ : 1 < P.dist 3 1 := (connected_pathGraph_add_one 3).one_lt_dist_of_ne_of_not_adj
    (by decide) (fun h => (by decide : ¬ ((3 : Fin 4).val + 1 = (1 : Fin 4).val ∨
      (1 : Fin 4).val + 1 = (3 : Fin 4).val)) (pathGraph_adj.mp h))
  norm_num [score, Fin.sum_univ_four, h₀₁, h₃₂, h₀₂.not_gt, h₀₂.ne', h₃₁,
    dist_eq_one_iff_adj.mpr mid, dist_eq_one_iff_adj.mpr mid.symm]

-- The central edge really is balanced; no opening whatsoever can force strictly more than two.
example (u : Fin 4) : ∃ v ≠ u, score P u v ≤ 2 := by
  have h := middle_score
  rw [edge_score (isTree_pathGraph_add_one 3) mid] at h
  have hb : 2 * (branch P 1 2).card = Fintype.card (Fin 4) := by
    have hn : (branch P 1 2).card = 2 := by exact_mod_cast h
    simp [hn]
  obtain ⟨v, hv, hle⟩ := balanced_edge_upper (isTree_pathGraph_add_one 3) mid hb u
  exact ⟨v, hv, by norm_num at hle; exact hle⟩

end MathlibExtTest.GameTheory.TreeVoronoiHalfShare
