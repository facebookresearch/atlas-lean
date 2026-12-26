/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Eigenspace.PolynomialPrimaryMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Notation

open Module Module.End Polynomial Matrix

noncomputable section

-- A length-two Jordan block at 1 and lines at -1 and 2. Squaring merges the first two primary
-- spaces but not the last, and the length-two block is not diagonalizable.
private def A : Matrix (Fin 4) (Fin 4) ℂ := !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 2]
private abbrev T : End ℂ (Fin 4 → ℂ) := A.toLin'

private theorem matrix_roots : T.charpoly.roots = {1, 1, -1, 2} := by
  have hu : A.IsUpperTriangular := by
    intro i j h; fin_cases i <;> fin_cases j <;> norm_num [A] at *
  rw [Matrix.charpoly_toLin', Matrix.charpoly_of_isUpperTriangular _ hu,
    Polynomial.roots_prod _ _ (by simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
  simp [A]; rfl

example : (T ^ 2).charpoly.roots = {1, 1, 1, 4} ∧
    finrank ℂ ((T ^ 2).maxGenEigenspace 1) = 3 ∧
    finrank ℂ ((T ^ 2).maxGenEigenspace 4) = 1 := by
  classical
  have h := roots_charpoly_aeval T (X ^ 2)
  rw [matrix_roots] at h
  have hr : (T ^ 2).charpoly.roots = {1, 1, 1, 4} := by norm_num at h ⊢; exact h
  refine ⟨hr, ?_, ?_⟩ <;>
    rw [LinearMap.finrank_maxGenEigenspace_eq, ← Polynomial.count_roots, hr] <;> norm_num

-- The second coordinate direction belongs to the generalized 1-space of the square, but not
-- to its ordinary 1-eigenspace. Counting only ordinary eigenvectors would miss this direction.
example : let v : Fin 4 → ℂ := ![0, 1, 0, 0]
    v ∈ (T ^ 2).maxGenEigenspace 1 ∧ v ∉ (T ^ 2).eigenspace 1 := by
  intro v
  have hv : T (T v) = ![2, 1, 0, 0] := by
    funext i; fin_cases i <;> norm_num [T, A, v, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hw : (T ^ 2 - 1 : End ℂ _) v = ![2, 0, 0, 0] := by
    change T (T v) - v = _; rw [hv]; funext i; fin_cases i <;> norm_num [v]
  constructor
  · apply ((T ^ 2).mem_maxGenEigenspace _ _).mpr
    refine ⟨2, ?_⟩; rw [one_smul, pow_two, mul_apply_eq_comp, hw]
    funext i; fin_cases i <;>
      norm_num [T, A, pow_two, mul_apply_eq_comp, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · intro he
    have h := mem_eigenspace_iff.mp he
    change T (T v) = (1 : ℂ) • v at h
    have h0 := congrFun (hv.symm.trans h) 0
    norm_num [v] at h0

-- Constant polynomials are allowed: every original root contributes to the same image.
example (c : ℂ) : (aeval T (C c)).charpoly.roots = {c, c, c, c} := by
  rw [roots_charpoly_aeval, matrix_roots]; simp

-- An empty fiber contributes no generalized vectors, not even when the operator has Jordan blocks.
example (μ : ℂ) (h : ∀ l : T.Eigenvalues, (l : ℂ) ^ 2 ≠ μ) :
    (T ^ 2).maxGenEigenspace μ = ⊥ := by
  have he := (maxGenEigenspace_aeval_directSum T (X ^ 2) μ).2
  have hbot : (⨆ l : {l : T.Eigenvalues // (X ^ 2 : ℂ[X]).eval (l : ℂ) = μ},
      T.maxGenEigenspace (l.val : ℂ)) = ⊥ := by
    apply bot_unique
    exact iSup_le fun l => (h l.val (by simpa using l.property)).elim
  simpa only [map_pow, aeval_X] using he.trans hbot
