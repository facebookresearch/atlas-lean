/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Graph.WeightedTopologicalOverlap
import Mathlib.Data.Fin.VecNotation

/-! # Boundary examples for weighted topological overlap -/

open WeightedTopologicalOverlap Matrix
open MathlibExt.Probability.Statistics.PCA (center colMean)

noncomputable section

private def x : Profile 2 := ⟨![-1, -1, 1, 1], 0, 2, by norm_num⟩
private def y : Profile 2 := ⟨![-1, 1, -1, 1], 0, 1, by norm_num⟩
private def z : Profile 2 := ⟨fun i => x.val i + y.val i, 0, 3, by norm_num [x, y]⟩
private def profiles : Fin 3 → Profile 2 := ![x, y, z]

private theorem three_weights :
    adjacency profiles 2 0 1 = 0 ∧ adjacency profiles 2 0 2 = 1 / 2 ∧
      adjacency profiles 2 1 2 = 1 / 2 := by
  norm_num [adjacency, profiles, Profile.pearson, Profile.centered, center, colMean,
    x, y, z, Fin.sum_univ_succ, Real.rpow_two, div_pow, sq_abs, Real.sq_sqrt]

private theorem indirect_overlap : overlap (adjacency profiles 2) 0 1 = 1 / 6 := by
  have h := adjacency_isWeightMatrix profiles (β := 2) (by norm_num)
  obtain ⟨hxy, hxz, hyz⟩ := three_weights
  norm_num [overlap, connectivity, Matrix.mul_apply, Fin.sum_univ_succ,
    h.diag, hxy, hxz, hyz, h.symm.apply (0 : Fin 3) 1, h.symm.apply (1 : Fin 3) 2]

private def edge (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = j then 0 else a

example (a : ℝ) : overlap (edge a) 0 1 = a := by
  simp [overlap, connectivity, edge, Matrix.mul_apply, Fin.sum_univ_succ]

example : overlap ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) 0 1 = 1 := by
  rw [overlap_adjMatrix _ (by decide)]
  norm_num [SimpleGraph.card_commonNeighbors_top (by decide : (0 : Fin 3) ≠ 1),
    SimpleGraph.complete_graph_degree, SimpleGraph.top_adj]

-- Duplicate `x` at a different vertex: the comparison edge is off the diagonal and has weight one.
private def comparison : Fin 3 → Profile 2 := ![x, z, x]

private theorem strict_power_test : StrictAnti (fun β : ℝ =>
    adjacency comparison β 0 1 / adjacency comparison β 0 2) := by
  apply strictAnti_adjacency_ratio _ (by decide) (by decide)
  · norm_num [comparison, Profile.pearson, Profile.centered, center, colMean, x, y, z,
      Fin.sum_univ_succ, abs_pos, div_ne_zero_iff]
  · have h16 : Real.sqrt 16 = 4 := (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2
      (by norm_num)
    have h32 : 4 < Real.sqrt 32 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    norm_num [comparison, Profile.pearson, Profile.centered, center, colMean, x, y, z,
      Fin.sum_univ_succ, h16, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
      div_lt_one (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 32))]
    linarith

example : (0 : ℝ) ^ (3 / 2 : ℝ) / (1 / 2 : ℝ) ^ (3 / 2 : ℝ) = 0 ∧
    (1 / 2 : ℝ) ^ (3 / 2 : ℝ) / (1 / 2 : ℝ) ^ (3 / 2 : ℝ) = 1 ∧
    (1 : ℝ) ^ (3 / 2 : ℝ) = 1 := by
  simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]

example : overlap (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by simp [overlap]

example : overlap (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 := by simp

example (x : Fin 0 → Profile 0) : IsWeightMatrix (adjacency x 1) :=
  adjacency_isWeightMatrix x le_rfl

example {n : ℕ} (a : ℝ) : ¬ ∃ x : Profile n, x.val = fun _ => a := by
  rintro ⟨x, hx⟩
  obtain ⟨s, t, h⟩ := x.property
  exact h (by simp [hx])

end
