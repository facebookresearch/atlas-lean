/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.TyaglovNilpotent
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.NormNum

/-! # Tests for the nilpotent realization of Tyaglov's sign pattern -/

open Matrix Polynomial Real
open MathlibExt.LinearAlgebra.TyaglovSignPatternSpectrallyArbitraryAIMAnalysisProblem140Wanted

-- The smallest order has a nonzero matrix whose square is zero.
example : ∃ A : Matrix (Fin 2) (Fin 2) ℝ, 0 < A 0 0 ∧ A 1 1 < 0 ∧ A ≠ 0 ∧ A ^ 2 = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := of fun i j =>
    (tyaglovPattern 2 i j : ℝ) / (2 * sin ((2 * (j : ℝ) + 1) * π / (2 * 2)))
  obtain ⟨hs, hnil, hindex⟩ := tyaglov_nilpotent_realization 2 (by decide)
  refine ⟨A, sign_eq_one_iff.mp ?_, sign_eq_neg_one_iff.mp ?_, ?_, hnil⟩
  · exact hs 0 0
  · exact hs 1 1
  · simpa [A] using hindex

-- Order five realizes the target X⁵, not merely an unspecified nilpotent matrix.
-- Its far corner vanishes, both off-diagonal signs are strict, and its fourth power survives.
example : ∃ A : Matrix (Fin 5) (Fin 5) ℝ, A.charpoly = X ^ 5 ∧ A ^ 4 ≠ 0 ∧
    A 0 4 = 0 ∧ 0 < A 2 3 ∧ A 3 2 < 0 := by
  let A : Matrix (Fin 5) (Fin 5) ℝ := of fun i j =>
    (tyaglovPattern 5 i j : ℝ) / (2 * sin ((2 * (j : ℝ) + 1) * π / (2 * 5)))
  obtain ⟨hs, hnil, hindex⟩ := tyaglov_nilpotent_realization 5 (by decide)
  have h : IsNilpotent A := ⟨5, hnil⟩
  refine ⟨A, ?_, hindex, sign_eq_zero_iff.mp (hs 0 4), sign_eq_one_iff.mp (hs 2 3),
    sign_eq_neg_one_iff.mp (hs 3 2)⟩
  simpa using sub_eq_zero.mp (A.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
