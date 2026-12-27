/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.ParallaxDistance
import Mathlib.Tactic.NormNum

open Real EuclideanGeometry WantedExt.Physics

-- Symmetric 45-degree right triangle (`b = d = 1`): `p = π / 4`, `∠ A S B = π / 2`.
example :
    let A : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let B : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 0, 0]
    let S : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    ∠ A S B / 2 = π / 4 ∧ 1 = 1 / tan (∠ A S B / 2) := by
  intro A B S
  have hAB : dist A B = 2 * 1 := by
    rw [EuclideanSpace.dist_eq]
    simp [A, B, Fin.sum_univ_three, Real.dist_eq]
    norm_num
  have hS : dist S A = dist S B := by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    simp [A, B, S, Fin.sum_univ_three, Real.dist_eq]
  have hSM : dist S (midpoint ℝ A B) = 1 := by
    rw [EuclideanSpace.dist_eq]
    have hM : midpoint ℝ A B = 0 := by
      ext i; fin_cases i <;> simp [A, B, midpoint_eq_smul_add]
    rw [hM]
    simp [S, Fin.sum_univ_three]
  have h := parallax_distance (b := 1) (d := 1) (by norm_num) (by norm_num) A B S hAB hS hSM
  refine ⟨?_, h.2.2.2⟩
  rw [h.2.2.1]
  simp [Real.arctan_one]

-- Small-angle parallax (`b = 1, d = 100`): `0 < p < π / 2`, `p = arctan (1 / 100)`.
example :
    let A : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let B : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 0, 0]
    let S : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 100, 0]
    0 < ∠ A S B / 2 ∧ ∠ A S B / 2 < π / 2 ∧ ∠ A S B / 2 = arctan (1 / 100) := by
  intro A B S
  have hAB : dist A B = 2 * 1 := by
    rw [EuclideanSpace.dist_eq]
    simp [A, B, Fin.sum_univ_three, Real.dist_eq]
    norm_num
  have hS : dist S A = dist S B := by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    simp [A, B, S, Fin.sum_univ_three, Real.dist_eq]
  have hSM : dist S (midpoint ℝ A B) = 100 := by
    rw [EuclideanSpace.dist_eq]
    have hM : midpoint ℝ A B = 0 := by
      ext i; fin_cases i <;> simp [A, B, midpoint_eq_smul_add]
    rw [hM]
    simp [S, Fin.sum_univ_three]
  have h := parallax_distance (b := 1) (d := 100) (by norm_num) (by norm_num) A B S hAB hS hSM
  exact ⟨h.1, h.2.1, h.2.2.1⟩

-- Obtuse full angle (`b = 2, d = 1`): `π / 2 < ∠ A S B < π`, `p = arctan 2`.
example :
    let A : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 0]
    let B : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-2, 0, 0]
    let S : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    π / 2 < ∠ A S B ∧ ∠ A S B / 2 = arctan 2 ∧ 1 = 2 / tan (∠ A S B / 2) := by
  intro A B S
  have hAB : dist A B = 2 * 2 := by
    rw [EuclideanSpace.dist_eq]
    simp [A, B, Fin.sum_univ_three, Real.dist_eq]
    norm_num
  have hS : dist S A = dist S B := by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    simp [A, B, S, Fin.sum_univ_three, Real.dist_eq]
  have hSM : dist S (midpoint ℝ A B) = 1 := by
    rw [EuclideanSpace.dist_eq]
    have hM : midpoint ℝ A B = 0 := by
      ext i; fin_cases i <;> simp [A, B, midpoint_eq_smul_add]
    rw [hM]
    simp [S, Fin.sum_univ_three]
  have h := parallax_distance (b := 2) (d := 1) (by norm_num) (by norm_num) A B S hAB hS hSM
  have hobt : π / 2 < ∠ A S B := by
    have hlt : π / 4 < arctan 2 := by
      rw [← Real.arctan_one]
      exact Real.arctan_strictMono (by norm_num)
    have hp : ∠ A S B / 2 = arctan 2 := by simpa using h.2.2.1
    linarith
  exact ⟨hobt, by simpa using h.2.2.1, h.2.2.2⟩
