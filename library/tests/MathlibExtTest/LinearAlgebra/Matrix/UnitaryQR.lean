/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.UnitaryQR

/-! Tests for normalized real and complex QR factorizations. -/

open Matrix
open scoped ComplexOrder

-- The complex phase must belong to Q, not to the positive diagonal of R.
example {n : ℕ} (Q : unitaryGroup (Fin n) ℂ) (R : Matrix (Fin n) (Fin n) ℂ)
    (hR : R.IsUpperTriangular) (hr : ∀ i, 0 < R i i)
    (h : Q.val * R = diagonal fun _ => Complex.I) : R = 1 := by
  let A : Matrix (Fin n) (Fin n) ℂ := diagonal fun _ => Complex.I
  have hu : A ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff']
    simp [A, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  let P : unitaryGroup (Fin n) ℂ := ⟨A, hu⟩
  have hA : LinearIndependent ℂ A.col :=
    linearIndependent_col_iff_isUnit.mpr (show IsUnit P.val from Unitary.isUnit_coe)
  have hex := existsUnique_unitary_mul_upperTriangular A hA
  have heq : (Q, R) = (P, 1) := hex.unique ⟨hR, hr, h.symm⟩
    ⟨blockTriangular_one, fun i => by simp, by simp [P]⟩
  exact congrArg Prod.snd heq

-- No nonemptiness assumption is needed for the real matrix of size zero.
example (A : Matrix (Fin 0) (Fin 0) ℝ) :
    ∃! p : unitaryGroup (Fin 0) ℝ × Matrix (Fin 0) (Fin 0) ℝ,
      p.2.IsUpperTriangular ∧ (∀ j, 0 < p.2 j j) ∧ A = p.1.val * p.2 :=
  existsUnique_unitary_mul_upperTriangular A (linearIndependent_empty_type)
