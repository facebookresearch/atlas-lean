/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.GlobalUnivalence

/-! Tests for Gale-Nikaido's Theorems 3 and 4: the identity map's Jacobian is the identity
matrix, and Theorem 4 applied to the identity map (a trivial but genuine instance of a
P-matrix-Jacobian univalent map) confirms it is injective on any closed box. -/

open Matrix MetaMathlibExt

namespace MathlibExtTest.Analysis.Calculus.GlobalUnivalence

/-- The Jacobian of the identity map is the identity matrix. -/
example (a : Fin 2 → ℝ) : jacobianMatrix id a = 1 := by
  funext i j
  rw [jacobianMatrix_apply_of_differentiableAt id a differentiableAt_id, fderiv_id]
  simp only [ContinuousLinearMap.id_apply, Matrix.one_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h]

private theorem isPMatrix_jacobianMatrix_id (a : Fin 2 → ℝ) : IsPMatrix (jacobianMatrix id a) := by
  have heq : jacobianMatrix id a = 1 := by
    funext i j
    rw [jacobianMatrix_apply_of_differentiableAt id a differentiableAt_id, fderiv_id]
    simp only [ContinuousLinearMap.id_apply, Matrix.one_apply]
    by_cases h : i = j
    · simp [h]
    · simp [h]
  rw [heq]
  intro ι' _ _ f hf
  have hsub : (1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix f f = (1 : Matrix ι' ι' ℝ) := by
    ext i j
    by_cases h : i = j
    · simp [h, Matrix.submatrix_apply, Matrix.one_apply]
    · simp [h, Matrix.submatrix_apply, hf.ne h]
  rw [hsub]
  simp

/-- Theorem 4, applied to the identity map on a closed box: the identity is injective there
(a trivial but genuine instance). -/
example (p q a b : Fin 2 → ℝ) (ha : a ∈ Set.Icc p q) (hb : b ∈ Set.Icc p q)
    (hab : id a = id b) : a = b :=
  eq_of_eq_of_mem_Icc p q id (fun _ _ => differentiableAt_id)
    (fun x _ => isPMatrix_jacobianMatrix_id x) a b ha hb hab

end MathlibExtTest.Analysis.Calculus.GlobalUnivalence
