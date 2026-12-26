/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.TreeSquaredDistanceNullity
import Mathlib.Tactic

/-!
# Sharpness and boundary cases of the squared-distance nullity bound

The five-vertex path attains the lower bound with nullity two. A triangle shows why the tree
assumption matters, and the three-vertex path has one degree-two vertex but a nonsingular
squared-distance matrix.
-/

namespace SquareTree

open SimpleGraph Matrix

private theorem endpoint_le_start_add_length {n : ℕ} {i j : Fin n}
    (w : (pathGraph n).Walk i j) : j.val ≤ i.val + w.length := by
  induction w with
  | nil => simp
  | cons h w ih =>
    rw [Walk.length_cons]
    rcases pathGraph_adj.mp h with h | h <;> omega

/- On an increasing interval of a path, distance is the endpoint difference. -/
private theorem pathGraph_dist_of_le {n : ℕ} {i j : Fin n} (h : i.val ≤ j.val) :
    (pathGraph n).dist i j = j.val - i.val := by
  apply le_antisymm
  · suffices upper : ∀ k, i.val ≤ k → ∀ hk : k < n,
        (pathGraph n).dist i ⟨k, hk⟩ ≤ k - i.val from upper j.val h j.isLt
    intro k hik
    induction k, hik using Nat.le_induction with
    | base => simp
    | succ k hik ih =>
      intro hk
      let a : Fin n := ⟨k, by omega⟩
      let b : Fin n := ⟨k + 1, hk⟩
      have hadj : (pathGraph n).Adj a b := pathGraph_adj.mpr (Or.inl rfl)
      have ht := hadj.reachable.dist_triangle_right i
      rw [dist_eq_one_iff_adj.mpr hadj] at ht
      have ha : (pathGraph n).dist i a ≤ k - i.val := ih a.isLt
      change (pathGraph n).dist i b ≤ k + 1 - i.val
      omega
  · obtain ⟨w, hw⟩ := (preconnected_pathGraph n i j).exists_walk_length_eq_dist
    have := endpoint_le_start_add_length w
    omega

/- Squaring eliminates the choice of orientation of the path. -/
private theorem pathGraph_dist_sq {n : ℕ} (i j : Fin n) :
    ((pathGraph n).dist i j : ℚ) ^ 2 = ((i.val : ℚ) - j.val) ^ 2 := by
  rcases le_total i.val j.val with h | h
  · rw [pathGraph_dist_of_le h, Nat.cast_sub h]
    ring
  · rw [dist_comm, pathGraph_dist_of_le h, Nat.cast_sub h]

/- The rational squared-distance matrix of the five-vertex path. -/
private noncomputable abbrev pathFiveSqDist : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of fun i j ↦ ((pathGraph 5).dist i j : ℚ) ^ 2

/- Exactly the three interior vertices have degree two. -/
private theorem pathFive_degree_two_vertices :
    (Finset.univ.filter fun v : Fin 5 ↦ (pathGraph 5).degree v = 2) = {1, 2, 3} := by
  decide

/- The five-vertex path has three degree-two vertices. -/
private theorem pathFive_degree_two_count :
    (Finset.univ.filter fun v : Fin 5 ↦ (pathGraph 5).degree v = 2).card = 3 := by
  rw [pathFive_degree_two_vertices]
  decide

/- The rectangular quadratic factorization is sharp on the first three vertices. -/
private theorem pathFive_sqDist_rank : pathFiveSqDist.rank = 3 := by
  apply le_antisymm
  · let A : Matrix (Fin 5) (Fin 3) ℚ := Matrix.of fun i ↦ ![(i.val : ℚ) ^ 2, -2 * i.val, 1]
    let B : Matrix (Fin 3) (Fin 5) ℚ := Matrix.of fun k j ↦ ![1, (j.val : ℚ), (j.val : ℚ) ^ 2] k
    have hfactor : pathFiveSqDist = A * B := by
      ext i j
      simp [pathFiveSqDist, pathGraph_dist_sq, Matrix.mul_apply, A, B, Fin.sum_univ_three]
      ring
    rw [hfactor]
    exact (rank_mul_le_left A B).trans A.rank_le_width
  · let u : Fin 3 → Fin 5 := Fin.castLE (by decide)
    have hdet : (pathFiveSqDist.submatrix u u).det = 8 := by
      norm_num [Matrix.det_fin_three, Matrix.submatrix_apply, pathFiveSqDist, pathGraph_dist_sq, u]
    have hr := rank_of_det_ne_zero (show (pathFiveSqDist.submatrix u u).det ≠ 0 by
      rw [hdet]
      norm_num)
    simpa only [hr, Fintype.card_fin] using pathFiveSqDist.rank_submatrix_le u u

/- The actual squared-distance matrix has nullity exactly two over the rationals. -/
private theorem pathFive_sqDist_nullity :
    Module.finrank ℚ (LinearMap.ker pathFiveSqDist.mulVecLin) = 2 := by
  have h := pathFiveSqDist.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, pathFive_sqDist_rank, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at h
  omega

-- Apply the general bound, then compare it with the independent rank computation.
example : 2 ≤ Module.finrank ℚ pathFiveSqDist.mulVecLin.ker := by
  have hn : 2 ≤ (Finset.univ.filter fun v : Fin 5 ↦ (pathGraph 5).degree v = 2).card := by
    rw [pathFive_degree_two_count]; decide
  have h := (isTree_pathGraph_add_one 4).degreeTwoCard_sub_one_le_finrank_ker_sqDist hn
  rwa [pathFive_degree_two_count] at h

end SquareTree

namespace SimpleGraph

private noncomputable abbrev sqDist {V : Type*} (G : SimpleGraph V) : Matrix V V ℚ :=
  Matrix.of fun i j ↦ (G.dist i j : ℚ) ^ 2

private lemma nullity_eq_zero_of_det_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℚ} (h : M.det ≠ 0) : Module.finrank ℚ M.mulVecLin.ker = 0 := by
  have hker : M.mulVecLin.ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_of_det_ne_zero h)
  simp [hker]

private abbrev K₃ : SimpleGraph (Fin 3) := ⊤
private abbrev P₃ := pathGraph 3

example (v : Fin 3) : K₃.degree v = 2 := by simp

example : K₃.Connected := connected_top

example : ¬ K₃.IsTree := by
  intro h
  obtain ⟨v, hv⟩ := h.exists_vert_degree_one_of_nontrivial
  simp at hv

private lemma triangle_count : (Finset.univ.filter fun v ↦ K₃.degree v = 2).card = 3 := by
  simp

-- Every distance is zero or one, so squaring preserves the ordinary distance matrix.
example : sqDist K₃ = Matrix.of (fun i j ↦ (K₃.dist i j : ℚ)) := by
  ext i j
  by_cases h : i = j <;> simp [sqDist, dist_top, h]

example : sqDist K₃ = Matrix.of (fun _ _ ↦ (1 : ℚ)) - 1 := by
  ext i j
  by_cases h : i = j <;> simp [sqDist, K₃, dist_top, h]

private lemma triangle_det : (sqDist K₃).det = 2 := by
  norm_num [Matrix.det_fin_three, sqDist, dist_top]

private lemma triangle_nullity : Module.finrank ℚ (sqDist K₃).mulVecLin.ker = 0 :=
  nullity_eq_zero_of_det_ne_zero (by rw [triangle_det]; decide)

example : ¬ ((Finset.univ.filter fun v ↦ K₃.degree v = 2).card - 1 ≤
    Module.finrank ℚ (sqDist K₃).mulVecLin.ker) := by
  rw [triangle_count, triangle_nullity]
  decide

example : P₃.IsTree := isTree_pathGraph_add_one 2

example : (Finset.univ.filter fun v ↦ P₃.degree v = 2) = {1} := by decide

private lemma path_det : (sqDist P₃).det = 8 := by
  norm_num [Matrix.det_fin_three, sqDist, SquareTree.pathGraph_dist_sq]

example : Module.finrank ℚ (sqDist P₃).mulVecLin.ker = 0 :=
  nullity_eq_zero_of_det_ne_zero (by rw [path_det]; decide)

end SimpleGraph
