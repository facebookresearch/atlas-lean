/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Eigenspace.DiagonalizationMultiplicity
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the geometric and algebraic multiplicity criterion -/

open Module Polynomial Matrix

-- Simple eigenvalues suffice: a nonzero eigenspace has dimension at least one.
example {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (hf : f.charpoly.Splits)
    (hs : ∀ μ, f.HasEigenvalue μ → f.charpoly.rootMultiplicity μ = 1) :
    ∃ (b : Basis (Fin (finrank K V)) K V) (d : Fin (finrank K V) → K),
      LinearMap.toMatrix b b f = diagonal d := by
  apply (f.exists_diagonal_basis_iff_finrank_eigenspace hf).mpr
  intro μ hμ
  apply le_antisymm (f.finrank_eigenspace_le _)
  rw [hs μ hμ]
  exact Submodule.one_le_finrank_iff.mpr hμ

-- A length-two nilpotent Jordan block has a double root but no diagonalizing basis.
example :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
    let f : Module.End ℚ (Fin 2 → ℚ) := A.toLin'
    ¬ ∃ (b : Basis (Fin (finrank ℚ (Fin 2 → ℚ))) ℚ (Fin 2 → ℚ))
      (d : Fin (finrank ℚ (Fin 2 → ℚ)) → ℚ), LinearMap.toMatrix b b f = diagonal d := by
  intro A f
  have ht : A.IsUpperTriangular := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [A]
  have hχ : f.charpoly = X ^ 2 := by
    rw [show f.charpoly = A.charpoly from Matrix.charpoly_toLin' _,
      A.charpoly_of_isUpperTriangular ht]
    simp [A, Fin.prod_univ_two, pow_two]
  have hf : f.charpoly.Splits := hχ ▸ Splits.X.pow 2
  intro h
  have h₀ : f.HasEigenvalue 0 :=
    (f.hasEigenvalue_iff_isRoot_charpoly 0).mpr (by simp [hχ, IsRoot.def])
  have hd := (f.exists_diagonal_basis_iff_finrank_eigenspace hf).mp h 0 h₀
  have htop : f.eigenspace 0 = ⊤ := Submodule.eq_top_of_finrank_eq (by
    simpa [hχ, ← Polynomial.count_roots, Polynomial.roots_X_pow] using hd)
  have hx : ![0, 1] ∈ f.eigenspace 0 := htop ▸ Submodule.mem_top
  have he := congrFun (Module.End.mem_eigenspace_iff.mp hx) 0
  norm_num [f, A, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at he
