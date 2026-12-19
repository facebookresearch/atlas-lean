/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.MirskyPrescribedDiagonal
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-! # Tests for prescribed diagonals and eigenvalues -/

open Finset Matrix Polynomial

-- With three zero eigenvalues, even the nonconstant, nonzero diagonal (1,2,-3) is
-- possible. Check nilpotence of the resulting conjugate, not just its trace.
example : let T : Matrix (Fin 3) (Fin 3) ℚ := !![0,1,0; 0,0,1; 0,0,0]
    ∃ L : Matrix (Fin 3) (Fin 3) ℚ, L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧
      let A := L⁻¹ * T * L
      A 0 0 = 1 ∧ A 1 1 = 2 ∧ A 2 2 = -3 ∧ A ^ 3 = 0 := by
  intro T
  let d : Fin 3 → ℚ := ![1, 2, -3]
  obtain ⟨L, hl, hdiag, h, hχ⟩ := exists_lower_triangular_conj_bidiagonal
    (fun _ : Fin 3 ↦ (0 : ℚ)) d (by norm_num [d, Fin.sum_univ_three])
  have eqT : (of fun i j : Fin 3 ↦ if i = j then (0 : ℚ) else if i.val + 1 = j.val then 1 else 0)
      = T := by decide
  rw [eqT] at h hχ
  let A := L⁻¹ * T * L
  have hc : A.charpoly = X ^ 3 := by simpa [A] using hχ
  have hz := A.aeval_self_charpoly
  rw [hc, map_pow, Polynomial.aeval_X] at hz
  exact ⟨L, hl, hdiag, h 0, h 1, h 2, hz⟩

-- The construction is over the coefficient field itself. In characteristic two
-- the diagonal (1,1) and eigenvalue list (0,0) have equal totals.
example : ∃ A : Matrix (Fin 2) (Fin 2) (ZMod 2), (∀ i, A i i = 1) ∧ A.charpoly = X ^ 2 := by
  obtain ⟨A, h, hχ⟩ := (exists_matrix_diag_charpoly_iff_sum_eq
    (fun _ : Fin 2 ↦ (0 : ZMod 2)) (fun _ ↦ 1)).mpr (by decide)
  exact ⟨A, h, by simpa using hχ⟩

-- A mismatched trace rules out any realizing matrix, not only triangular ones.
example : ¬ ∃ A : Matrix (Fin 2) (Fin 2) ℚ, (∀ i, A i i = 2) ∧ A.charpoly = X ^ 2 := by
  rintro ⟨A, h, hχ⟩
  have e := (exists_matrix_diag_charpoly_iff_sum_eq (fun _ : Fin 2 ↦ (0 : ℚ)) (fun _ ↦ 2)).mp
    ⟨A, h, by simpa using hχ⟩
  norm_num at e
