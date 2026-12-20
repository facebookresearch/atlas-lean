/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.InsulatedHeatDiffusion
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the insulated heat diffusion matrix

On the path `0 — 1 — 2`, with degrees `1, 2, 1` and `β = 1 / 2`, the insulated heat diffusion
matrix is
`F = !![7 / 12, 1 / 6, 1 / 12; 1 / 3, 2 / 3, 1 / 3; 1 / 12, 1 / 6, 7 / 12]`.
-/

open Matrix SimpleGraph

private theorem path_degree_pos : ∀ v, 0 < (pathGraph 3).degree v := by decide

/-- The normalized adjacency matrix `W i j = [i ∼ j] / deg j` of the path `0 — 1 — 2`. -/
private theorem path_normAdj :
    (Matrix.of fun i j : Fin 3 ↦
        if (pathGraph 3).Adj i j then ((pathGraph 3).degree j : ℝ)⁻¹ else 0) =
      !![0, 1 / 2, 0; 1, 0, 1; 0, 1 / 2, 0] := by
  have h0 : (pathGraph 3).degree 0 = 1 := by decide
  have h1 : (pathGraph 3).degree 1 = 2 := by decide
  have h2 : (pathGraph 3).degree 2 = 1 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, pathGraph_adj]

/-- The matrix `I - (1 - β) W` of the path for `β = 1 / 2` has the inverse `2 F`: their product
is the identity. -/
private theorem path_inv :
    (1 - (1 - 1 / 2 : ℝ) • Matrix.of fun i j : Fin 3 ↦
        if (pathGraph 3).Adj i j then ((pathGraph 3).degree j : ℝ)⁻¹ else 0)⁻¹ =
      !![7 / 6, 1 / 3, 1 / 6; 2 / 3, 4 / 3, 2 / 3; 1 / 6, 1 / 3, 7 / 6] := by
  refine inv_eq_right_inv ?_
  have h0 : (pathGraph 3).degree 0 = 1 := by decide
  have h1 : (pathGraph 3).degree 1 = 2 := by decide
  have h2 : (pathGraph 3).degree 2 = 1 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.sub_apply, Matrix.one_apply, h0, h1, h2,
      pathGraph_adj] <;> norm_num

/-- The insulated heat diffusion matrix of the path `0 — 1 — 2` for `β = 1 / 2`. -/
example : (pathGraph 3).insulatedHeatDiffusionMatrix (1 / 2) =
    !![7 / 12, 1 / 6, 1 / 12; 1 / 3, 2 / 3, 1 / 3; 1 / 12, 1 / 6, 7 / 12] := by
  rw [insulatedHeatDiffusionMatrix, path_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- Non-vacuity: the path has no isolated vertex, so each column of its insulated heat diffusion
matrix for `β = 1 / 2` sums to `1`. -/
example (j : Fin 3) : ∑ i, (pathGraph 3).insulatedHeatDiffusionMatrix (1 / 2) i j = 1 :=
  ((pathGraph 3).insulatedHeatDiffusionMatrix_spec path_degree_pos (by norm_num)
    (by norm_num)).2.1.2 j

/-- The matrix is not symmetric: `F 0 1 = 1 / 6` is not zero and the degrees `1` and `2` of `0`
and `1` differ, so `F 0 1 ≠ F 1 0`. -/
example : (pathGraph 3).insulatedHeatDiffusionMatrix (1 / 2) 0 1 ≠
    (pathGraph 3).insulatedHeatDiffusionMatrix (1 / 2) 1 0 := by
  have hF : (pathGraph 3).insulatedHeatDiffusionMatrix (1 / 2) 0 1 = 1 / 6 := by
    rw [insulatedHeatDiffusionMatrix, path_inv]
    norm_num
  rw [Ne, ((pathGraph 3).insulatedHeatDiffusionMatrix_spec path_degree_pos (by norm_num)
    (by norm_num)).2.2.2.1.2 0 1, hF]
  have h0 : (pathGraph 3).degree 0 = 1 := by decide
  have h1 : (pathGraph 3).degree 1 = 2 := by decide
  norm_num [h0, h1]

/-- The hypothesis of no isolated vertex is needed: the one-vertex graph without edges has
`W = 0`, so `F = β I`, whose column sums are `β = 1 / 2`, not `1`. -/
example : ∑ i, (⊥ : SimpleGraph (Fin 1)).insulatedHeatDiffusionMatrix (1 / 2) i 0 = 1 / 2 := by
  simp [insulatedHeatDiffusionMatrix]

/-- Column `0` of the exchanged heat matrix `E = F D_h` of the path for `β = 1 / 2` and the scores
`h = (3, 0, 1)` is the equilibrium of the heat `3` placed on `0`: the vector `(7 / 4, 1, 1 / 4)`
solves `x = β h_0 e_0 + (1 - β) W x`, so it is that column, `3` times column `0` of `F`. -/
example : (![7 / 4, 1, 1 / 4] : Fin 3 → ℝ) = fun i ↦
    ((pathGraph 3).insulatedHeatDiffusionMatrix (1 / 2) *
      diagonal (![3, 0, 1] : Fin 3 → ℝ)) i 0 := by
  refine ((pathGraph 3).insulatedHeatDiffusionMatrix_mul_diagonal_equilibrium path_degree_pos
    (β := 1 / 2) (by norm_num) (by norm_num) ![3, 0, 1] 0 _).1 ?_
  simp only [path_normAdj]
  funext i
  fin_cases i <;> simp <;> norm_num

/-- A zero score gives a zero column: the only equilibrium of no heat source is `x = 0`, because
`I - (1 - β) W` is invertible. -/
example (x : Fin 3 → ℝ)
    (hx : x = (1 - 1 / 2 : ℝ) • ((Matrix.of fun i j : Fin 3 ↦
      if (pathGraph 3).Adj i j then ((pathGraph 3).degree j : ℝ)⁻¹ else 0) *ᵥ x)) :
    x = 0 := by
  have := ((pathGraph 3).insulatedHeatDiffusionMatrix_mul_diagonal_equilibrium path_degree_pos
    (β := 1 / 2) (by norm_num) (by norm_num) (0 : Fin 3 → ℝ) 0 x).1 (by simpa using hx)
  rw [this]
  funext i
  simp

/-- The exchanged heat matrix need not be symmetric. -/
example : ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj) (β : ℝ) (h : Fin 2 → ℝ),
    (∀ v, 0 < G.degree v) ∧ 0 < β ∧ β ≤ 1 ∧ (∀ i, 0 ≤ h i) ∧
      ¬ (G.insulatedHeatDiffusionMatrix β * diagonal h).IsSymm :=
  exists_not_isSymm_insulatedHeatDiffusionMatrix_mul_diagonal
