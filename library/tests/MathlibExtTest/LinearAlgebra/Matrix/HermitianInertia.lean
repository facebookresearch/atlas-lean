/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.HermitianInertia

/-! # Tests for the positive and negative indices of a Hermitian matrix -/

open Matrix

-- A repeated positive eigenvalue contributes twice; zero contributes to neither index.
example :
    let d : Fin 4 → ℝ := ![2, 2, -1, 0]
    let A := diagonal fun i ↦ (d i : ℂ)
    IsGreatest A.positiveSubspaceDims 2 ∧ IsGreatest (-A).positiveSubspaceDims 1 := by
  intro d A
  have h := isGreatest_positiveSubspaceDims_of_diagonalization (A := A) 1 (by simp) d (by simp [A])
  have hp : {i | 0 < d i} = ({0, 1} : Set (Fin 4)) := by
    ext i
    fin_cases i <;> norm_num [d, Matrix.cons_val_fin_one]
  have hn : {i | d i < 0} = ({2} : Set (Fin 4)) := by
    ext i
    fin_cases i <;> norm_num [d, Matrix.cons_val_fin_one]
  simpa [hp, hn] using h

-- A positive subspace cannot exceed the eigenvalue count.
example {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (V : Submodule ℂ (n → ℂ)) (hV : ∀ x ∈ V, x ≠ 0 → 0 < (star x ⬝ᵥ A *ᵥ x).re) :
    Module.finrank ℂ V ≤ {i | 0 < hA.eigenvalues i}.ncard :=
  hA.isGreatest_positiveSubspaceDims.1.2 ⟨V, rfl, hV⟩

-- A general change of basis need not preserve individual eigenvalues.
example {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (P : Matrix n n ℂ) (hP : IsUnit P.det) :
    {i | (isHermitian_conjTranspose_mul_mul P hA).eigenvalues i < 0}.ncard =
      {i | hA.eigenvalues i < 0}.ncard :=
  (hA.card_eigenvalues_sign_congr P hP).2.1
