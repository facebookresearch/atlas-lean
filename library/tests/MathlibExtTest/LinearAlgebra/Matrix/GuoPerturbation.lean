/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.GuoPerturbation
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Matrix Polynomial
open scoped NNReal ENNReal

-- The two marked eigenvalues coincide and the input has only one eigenvector direction.
-- No preservation of Jordan form or positive Perron eigenvector can be assumed here.
example (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, 0 ≤ B i j) ∧
      (B.map (algebraMap ℝ ℂ)).charpoly = (X - 1) * (X - C (s : ℂ)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  let M := A.map (algebraMap ℝ ℂ)
  have poly : M.charpoly = X ^ 2 := by
    rw [charpoly_fin_two]; norm_num [M, A, trace, det_fin_two, Fin.sum_univ_two]
  have rad : spectralRadius ℂ M = 0 := by
    rw [spectralRadius_eq_of_unital]; apply le_antisymm _ bot_le
    apply iSup₂_le; intro z hz
    have h := (mem_spectrum_iff_isRoot_charpoly.mp hz).eq_zero
    rw [poly] at h; simp at h; simp [h]
  have nonneg (i j) : 0 ≤ A i j := by fin_cases i <;> fin_cases j <;> norm_num [A]
  obtain ⟨B, nn, ch⟩ := exists_nonnegative_guo_perturbation (n := 0) A nonneg 0 0 0
    (by simpa [M] using rad) (by simpa [M, pow_two] using poly) 1 (by norm_num) s hs
  exact ⟨B, nn, by simpa using ch⟩

-- A four-cycle has the conjugate pair i,-i. Mark the real roots 1,-1 and choose the
-- positive perturbation: the pair remains untouched while the real roots become 2,0.
example : ∃ B : Matrix (Fin 4) (Fin 4) ℝ, (∀ i j, 0 ≤ B i j) ∧
    (B.map (algebraMap ℝ ℂ)).charpoly =
      (X - C 2) * X * ((X - C Complex.I) * (X + C Complex.I)) := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0]
  let M := A.map (algebraMap ℝ ℂ)
  have poly : M.charpoly = (X - 1) * (X + 1) * ((X - C Complex.I) * (X + C Complex.I)) := by
    apply Polynomial.funext; intro z; rw [eval_charpoly, det_succ_row_zero]
    norm_num [M, A, Fin.sum_univ_four, det_fin_three, scalar_apply, diagonal_apply,
      submatrix_apply, Fin.succAbove, Matrix.sub_apply]
    linear_combination (norm := ring_nf) (z ^ 2 - 1) * Complex.I_sq
  have rad : spectralRadius ℂ M = 1 := by
    rw [spectralRadius_eq_of_unital]; apply le_antisymm
    · apply iSup₂_le; intro z hz
      have h := (mem_spectrum_iff_isRoot_charpoly.mp hz).eq_zero
      rw [poly] at h; simp [sub_eq_zero, add_eq_zero_iff_eq_neg] at h
      rcases h with ((h | h) | (h | h)) <;> simp [h]
    · have mem : (1 : ℂ) ∈ spectrum ℂ M :=
        mem_spectrum_iff_isRoot_charpoly.mpr (by simp [poly, IsRoot])
      simpa using le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ spectrum ℂ M) ↦ (‖k‖₊ : ℝ≥0∞)) 1 mem
  let L : Multiset ℂ := {Complex.I, -Complex.I}
  have nonneg (i j) : 0 ≤ A i j := by fin_cases i <;> fin_cases j <;> norm_num [A]
  obtain ⟨B, nn, ch⟩ := exists_nonnegative_guo_perturbation (n := 2) A nonneg 1 (-1) L
    (by simpa [M] using rad) (by simpa [L, M] using poly) 1 (by norm_num) 1 (Or.inl rfl)
  have two : C (2 : ℂ) = (1 : ℂ[X]) + 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
  exact ⟨B, nn, by simpa [L, two] using ch⟩
