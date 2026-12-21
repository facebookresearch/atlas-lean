/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RealJordanCanonicalForm

/-! # Tests for real Jordan canonical form -/

open WantedExt.LinearAlgebra.RealJordanFormWanted
open MathlibExt.LinearAlgebra.Matrix.RealJordanForm (IsComplexForm)

-- The empty matrix is not excluded by the existence theorem.
example : ∃ (r : ℕ) (B : Fin r → Block), IsRealForm (0 : Matrix (Fin 0) (Fin 0) ℝ) B :=
  (real_jordan_form 0).1

-- A pair in a real presentation contributes equally at the two distinct complex roots.
example {n r s : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin r → Block) (hB : IsRealForm A B)
    (d : Fin s → ℕ) (z : Fin s → ℂ) (h : IsComplexForm A d z) (k : ℕ) :
    complexMultiplicity d z Complex.I k = complexMultiplicity d z (-Complex.I) k := by
  obtain ⟨hp, hm⟩ := ((real_jordan_form A).2 B hB).2.2 d z h |>.2 0 1 k zero_lt_one
  simpa using hp.trans hm.symm

-- For a positive quadratic factor at length one the preceding nullity term vanishes.
example {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin r → Block) (h : IsRealForm A B) :
    2 * powerNullity (A ^ 2 + 1) 1 =
      powerNullity (A ^ 2 + 1) 2 + 2 * multiplicity B (.pair 0 1 1) := by
  have hz (M : Matrix (Fin n) (Fin n) ℝ) : powerNullity M 0 = 0 := by
    simp [powerNullity]
    change LinearMap.ker (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = ⊥
    simp
  simpa [hz] using ((real_jordan_form A).2 B h).2.1 0 1 1 zero_lt_one zero_lt_one
