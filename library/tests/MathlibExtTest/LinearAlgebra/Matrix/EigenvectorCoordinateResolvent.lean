/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.EigenvectorCoordinateResolvent
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests of the deleted-coordinate resolvent formula -/

open Matrix Complex

namespace EigenvectorCoordinateTest

private def A : Matrix (Fin 3) (Fin 3) ℂ := !![1, 1, 0; 1, 1, 0; 0, 0, 1]
private abbrev tailIdx := (0 : Fin 3).succAbove
private def M : Matrix (Fin 2) (Fin 2) ℂ := A.submatrix tailIdx tailIdx
private def x : Fin 2 → ℂ := fun k => A (tailIdx k) 0

private lemma hM : M = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [M, A, submatrix_apply, Matrix.one_apply, tailIdx]

private lemma hR : scalar (Fin 2) (2 : ℂ) - M = 1 := by
  rw [hM]; ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]

private lemma hx : ∑ k, normSq (x k) = 1 := by
  norm_num [x, A, tailIdx, Fin.sum_univ_two]

-- For this order-three Hermitian matrix the correct scalar quadratic form is 1.
-- Counting that same scalar once per remaining index would give 1/3 rather than 1/2.
example (v : Fin 3 → ℂ) (hv : A *ᵥ v = (2 : ℂ) • v) (hu : ∑ i, normSq (v i) = 1) :
    normSq (v 0) = 1 / 2 ∧ normSq (v 0) ≠ 1 / (1 + ∑ _k : Fin 2, (∑ k, normSq (x k))) := by
  have h := eigenvector_coordinate_normSq_eq_resolvent A 2 v hv hu 0
    (by change M.charpoly.eval 2 ≠ 0; rw [eval_charpoly, hR, det_one]; norm_num)
  change normSq (v 0) = 1 / (1 + ∑ k, normSq (((scalar (Fin 2) (2 : ℂ) - M)⁻¹ *ᵥ x) k)) at h
  have hhalf : normSq (v 0) = 1 / 2 := by
    rw [hR, inv_one, one_mulVec, hx] at h
    norm_num at h ⊢
    exact h
  exact ⟨hhalf, by rw [hhalf, hx]; norm_num [Fin.sum_univ_two]⟩

-- The preceding test has actual unit eigenvectors at 2.
example : A.IsHermitian ∧ ∃ v : Fin 3 → ℂ,
    A *ᵥ v = (2 : ℂ) • v ∧ ∑ i, normSq (v i) = 1 ∧ normSq (v 0) = 1 / 2 := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, conjTranspose_apply]
  · let a : ℂ := (1 + I) / 2
    refine ⟨![a, a, 0], ?_, ?_⟩
    · ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
    · norm_num [a, Fin.sum_univ_succ, map_div₀, Complex.normSq_apply]

-- Non-Hermitian, nonreal eigenvalue, and the selected coordinate is the last, not the first.
private noncomputable def T : Matrix (Fin 2) (Fin 2) ℂ := !![0, 3 * I; 0, 4 * I]

example (v : Fin 2 → ℂ) (hv : T *ᵥ v = (4 * I) • v) (hu : ∑ i, normSq (v i) = 1) :
    normSq (v 1) = 16 / 25 := by
  let j := (1 : Fin 2)
  let R := scalar (Fin 1) (4 * I) - T.submatrix j.succAbove j.succAbove
  let x₁ : Fin 1 → ℂ := fun k => T (j.succAbove k) j
  have hr : R.det ≠ 0 := by
    rw [det_fin_one]; change 4 * I - 0 ≠ 0; simp
  have hsol : R *ᵥ (fun _ => (3 / 4 : ℂ)) = x₁ := by
    ext k; fin_cases k; simp [R, T, j, x₁, Matrix.mulVec, dotProduct, submatrix_apply,
      Matrix.scalar_apply, diagonal_apply]; ring
  have hy : R⁻¹ *ᵥ x₁ = fun _ => (3 / 4 : ℂ) := by
    rw [← hsol, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hr), one_mulVec]
  have h := eigenvector_coordinate_normSq_eq_resolvent T (4 * I) v hv hu j
    (by rwa [eval_charpoly])
  change normSq (v 1) = 1 / (1 + ∑ k, normSq ((R⁻¹ *ᵥ x₁) k)) at h
  rw [hy] at h
  norm_num at h ⊢
  exact h

end EigenvectorCoordinateTest
