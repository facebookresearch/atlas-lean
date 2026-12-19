/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.MaxVolumeCross
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # A tied negative pivot, a nonzero cross error, and the singular-value scale -/

open Matrix

namespace MaxVolumeCrossTests

private abbrev H : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 1, 1]
private abbrev e : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩

@[simp] private lemma e_apply (j : Fin 1) : e j = 0 := rfl

-- Each entry is a maximum-volume one-by-one pivot. Choosing -1 gives missing-corner error 2,
-- strictly larger than σ₂ = √2, so the theorem cannot simply drop its factor r+1.
example : let U := H.submatrix e e
    let err := |(H - H.submatrix id e * U⁻¹ * H.submatrix e id) 1 1|
    err = 2 ∧ H.toEuclideanLin.singularValues 1 < err ∧
      err ≤ 2 * H.toEuclideanLin.singularValues 1 := by
  intro U err
  have detU : U.det = -1 := by norm_num [det_fin_one, U, H, submatrix_apply]
  have maxU (f g : Fin 1 ↪ Fin 2) : |(H.submatrix f g).det| ≤ |U.det| := by
    rw [detU, det_fin_one]; change |H (f 0) (g 0)| ≤ _
    generalize f 0 = a; generalize g 0 = b
    fin_cases a <;> fin_cases b <;> norm_num [H]
  have inv : U⁻¹ = -1 := by
    apply inv_eq_right_inv; ext i j; fin_cases i; fin_cases j
    norm_num [U, H, submatrix_apply, Matrix.mul_apply]
  have miss : err = 2 := by
    dsimp only [err]; rw [inv]; norm_num [H, Matrix.mul_apply, submatrix_apply]
  have gram : Hᵀ * H = (2 : ℝ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [H, Matrix.mul_apply, Fin.sum_univ_two]
  let F := H.toEuclideanLin
  have mapGram : F.adjoint ∘ₗ F = (2 : ℝ) • LinearMap.id := by
    have h : (Hᵀ * H).toEuclideanLin = F.adjoint ∘ₗ F := by
      change (Hᵀ * H).toLpLin 2 2 = _; rw [toLpLin_mul 2 2 2]
      exact congrArg (· ∘ₗ F) (by simpa only [conjTranspose_eq_transpose_of_trivial] using
        toEuclideanLin_conjTranspose_eq_adjoint H)
    rw [← h, gram, map_smul, toEuclideanLin_eq_toLin_orthonormal, toLin_one]
  obtain ⟨v, hv⟩ := (F.hasEigenvalue_adjoint_comp_self_sq_singularValues (n := 1)
    (by rw [finrank_euclideanSpace_fin]; decide)).exists_hasEigenvector
  have ev := hv.apply_eq_smul
  rw [mapGram] at ev
  have sq : F.singularValues 1 ^ 2 = 2 := smul_left_injective ℝ hv.2 ev.symm
  have bound := abs_cross_error_le_of_maximal_minor H e e (by change U.det ≠ 0; rw [detU]; norm_num)
    maxU 1 1
  refine ⟨miss, ?_, ?_⟩
  · rw [miss]; change F.singularValues 1 < 2; nlinarith
  · change err ≤ ((1 : ℕ) + 1 : ℝ) * H.toEuclideanLin.singularValues 1 at bound
    norm_num at bound; exact bound

end MaxVolumeCrossTests
