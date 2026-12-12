/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Graph.LaplacianScore
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for Laplacian and spectral graph-signal scores -/

open Matrix WeightedGraphSignal
open scoped InnerProductSpace

namespace WeightedGraphSignalTest

-- An endpoint indicator on the three-vertex path. Its arithmetic mean is 1/3, not 1/4.
private def path : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1; 0, 1, 0]
private def spike : Fin 3 → ℝ := ![1, 0, 0]

private theorem path_symm : path.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem path_deg : ∀ v, 0 < degree path v := by
  intro v
  fin_cases v <;> norm_num [degree, path, Fin.sum_univ_succ]

example : mean path spike = 1 / 4 ∧ variance path spike = 3 / 4 ∧ edgeEnergy path spike = 1 := by
  norm_num [mean, variance, centered, degree, edgeEnergy, path, spike, Fin.sum_univ_succ]

example : rayleigh path spike = 1 ∧ laplacianScore path spike = some (4 / 3) := by
  simp only [laplacianScore, rayleigh_eq_edgeEnergy path path_symm path_deg]
  norm_num [variance, centered, mean, degree, edgeEnergy, path, spike, Fin.sum_univ_succ]

-- Squared weights sum to one for this nonzero signal, but not for the zero signal.
example : ∑ i, eigenscore path path_symm spike i ^ 2 = 1 := by
  apply sum_eigenscore_sq path path_symm path_deg
  intro h
  have := congrFun h 0
  norm_num [spike] at this

example : ∑ i, eigenscore path path_symm 0 i ^ 2 = 0 := by
  have hz : scaled path 0 = 0 := by ext v; simp [scaled]
  simp [eigenscore, hz]

example : laplacianScore path (fun _ => 7) = none := by
  norm_num [laplacianScore, variance, centered, mean, degree, path, Fin.sum_univ_succ]

-- On two components a nonconstant, globally centered signal can have exactly zero score.
private def matching : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

private def contrast : Fin 4 → ℝ := ![1, 1, -1, -1]

private theorem matching_symm : matching.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem matching_deg : ∀ v, 0 < degree matching v := by
  intro v
  fin_cases v <;> norm_num [degree, matching, Fin.sum_univ_succ]

example : variance matching contrast = 4 ∧ laplacianScore matching contrast = some 0 := by
  simp only [laplacianScore, rayleigh_eq_edgeEnergy matching matching_symm matching_deg]
  norm_num [variance, centered, mean, degree, edgeEnergy, matching, contrast, Fin.sum_univ_succ]

-- The normalized matrix is itself zero on a one-vertex positive loop, not the identity.
example : normalized (!![3] : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
  have h : laplacian (!![3] : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [laplacian, degree, Fin.sum_univ_succ]
  simp [normalized, h]

-- Eigenscores have a sign: reversing a signal reverses its projection, not its magnitude.
example (i : Fin (Fintype.card (Fin 3))) :
    eigenscore path path_symm (-spike) i = -eigenscore path path_symm spike i := by
  have hs : scaled path (-spike) = -scaled path spike := by ext v; simp [scaled]
  simp [eigenscore, hs, neg_div]

-- A loop gives unequal square degrees: symmetric and random-walk normalization differ.
private def weighted : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 3]

example : normalized weighted 0 1 = -(1 / 2) ∧ randomWalk weighted 0 1 = -1 ∧
    randomWalk weighted 1 0 = -(1 / 4) := by
  have hs : √(4 : ℝ) = 2 := (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
  norm_num [normalized, invSqrtDegree, randomWalk, laplacian, Matrix.mul_apply,
    Matrix.diagonal_apply, degree, weighted, Fin.sum_univ_succ, hs]

-- At an isolated vertex the inverse-degree cancellation giving I − D⁻¹ A would fail.
example : randomWalk (0 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 1 := by
  intro h
  have hf := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) h
  norm_num [randomWalk, laplacian, degree] at hf

end WeightedGraphSignalTest
