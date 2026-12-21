/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.ProjectionDifference
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.ProjectionDifference

-- Specialize the public result to a prescribed diagonal list, without making any assumption
-- about the ordering of the eigenvalues returned by the Hermitian spectral theorem.
private theorem diag_test {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) :
    (∃ P Q : Matrix n n ℂ, IsStarProjection P ∧ IsStarProjection Q ∧
      diagonal (fun i ↦ (d i : ℂ)) = P - Q) ↔
    (∀ i, |d i| ≤ 1) ∧ ∀ r : ℝ, 0 < r → r < 1 →
      (Finset.univ.filter (fun i ↦ d i = r)).card =
        (Finset.univ.filter (fun i ↦ d i = -r)).card := by
  classical
  let D := diagonal fun i ↦ (d i : ℂ)
  have hD : D.IsHermitian := isHermitian_diagonal_iff.mpr fun _ ↦ by simp [IsSelfAdjoint]
  have h : Finset.univ.val.map hD.eigenvalues = Finset.univ.val.map d := by
    have h := hD.roots_charpoly_eq_eigenvalues.symm
    rw [show D.charpoly.roots = Finset.univ.val.map (fun i ↦ (d i : ℂ)) by
      dsimp only [D]; rw [charpoly_diagonal, Polynomial.roots_prod]
      · simp
      · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]] at h
    simpa [Multiset.map_map, Function.comp_def] using congrArg (Multiset.map Complex.re) h
  have hmem (r : ℝ) : (∃ i, hD.eigenvalues i = r) ↔ (∃ i, d i = r) := by
    simpa using congrArg (r ∈ ·) h
  have hc (r : ℝ) : (Finset.univ.filter (fun i ↦ hD.eigenvalues i = r)).card =
      (Finset.univ.filter (fun i ↦ d i = r)).card := by
    have hh := congrArg (Multiset.countP (· = r)) h
    change (Multiset.map hD.eigenvalues Finset.univ.val).countP (· = r) =
      (Multiset.map d Finset.univ.val).countP (· = r) at hh
    simp only [Multiset.countP_map] at hh
    simpa only [Multiset.countP_eq_card_filter, Finset.card_def, Finset.filter_val,
      Function.comp_apply] using hh
  rw [hD.exists_sub_starProjections_iff]
  simp_rw [hc]
  apply and_congr_left'; constructor
  · intro hb i; obtain ⟨j, hj⟩ := (hmem (d i)).mpr ⟨i, rfl⟩; rw [← hj]; exact hb j
  · intro hb i; obtain ⟨j, hj⟩ := (hmem (hD.eigenvalues i)).mp ⟨i, rfl⟩; rw [← hj]; exact hb j

-- A symmetric spectrum as a set is insufficient: 1/2 occurs twice, -1/2 just once.
example : let d : Fin 3 → ℝ := ![1/2, 1/2, -1/2]
    ¬ ∃ P Q : Matrix (Fin 3) (Fin 3) ℂ, IsStarProjection P ∧ IsStarProjection Q ∧
      diagonal (fun i ↦ (d i : ℂ)) = P - Q := by
  intro d h
  have hh := ((diag_test d).mp h).2 (1/2) (by norm_num) (by norm_num)
  have u : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [u] at hh
  norm_num [d, Finset.filter_insert, Finset.filter_singleton] at hh

-- Unequal endpoint multiplicities are allowed even with a genuine interior pair.
example (r : ℝ) (hr : 0 < r) (hu : r < 1) :
    let d : Fin 4 → ℝ := ![1, 1, r, -r]
    ∃ P Q : Matrix (Fin 4) (Fin 4) ℂ, IsStarProjection P ∧ IsStarProjection Q ∧
      diagonal (fun i ↦ (d i : ℂ)) = P - Q := by
  intro d
  apply (diag_test d).mpr
  constructor
  · intro i; fin_cases i <;> simp [d, abs_of_pos hr, hu.le]
  · intro t ht ht'
    have h1 : (1 : ℝ) ≠ t := ne_of_gt ht'
    have h2 : (1 : ℝ) ≠ -t := by linarith
    have h3 : -r ≠ t := by linarith
    have h4 : r ≠ -t := by linarith
    have u : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    rw [u]
    by_cases h : r = t
    · subst t; simp [d, Finset.filter_insert, Finset.filter_singleton, h1, h2, h3, h4]
    · simp [d, Finset.filter_insert, Finset.filter_singleton, h1, h2, h3, h4, h]

-- Pairing alone does not replace the spectral bound: even a balanced pair outside [-1,1] fails.
example (r : ℝ) (hr : 1 < r) : let d : Fin 2 → ℝ := ![r, -r]
    ¬ ∃ P Q : Matrix (Fin 2) (Fin 2) ℂ, IsStarProjection P ∧ IsStarProjection Q ∧
      diagonal (fun i ↦ (d i : ℂ)) = P - Q := by
  intro d h
  have hb := ((diag_test d).mp h).1 0
  change |r| ≤ 1 at hb
  exact hr.not_ge ((le_abs_self r).trans hb)

end MathlibExtTest.LinearAlgebra.Matrix.ProjectionDifference
