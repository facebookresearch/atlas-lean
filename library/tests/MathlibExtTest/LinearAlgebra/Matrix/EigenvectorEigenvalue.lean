/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.EigenvectorEigenvalue
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for the eigenvector–eigenvalue identity -/

open Matrix

namespace EigenvectorEigenvalueTest

-- A nonorthogonal integral eigenbasis: the left factor really is a row of its inverse.
-- The gap is −2, not a unit in ℤ, so division by it would not be available.
example : (scalar (Fin 2) (1 : ℤ) - !![1, 2; 0, 3]).adjugate = !![-2, 2; 0, 0] := by
  let S : (Matrix (Fin 2) (Fin 2) ℤ)ˣ := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by decide, by decide⟩
  have h := adjugate_eigenvalue_sub_of_diagonalization !![1, 2; 0, 3] ![1, 3] S (by decide) 0
  exact h.trans (by decide)

-- With a repeated eigenvalue the entire adjugate vanishes, not just one diagonal entry.
example {R : Type*} [CommRing R] {A : Matrix (Fin 3) (Fin 3) R} (a b : R)
    (S : (Matrix (Fin 3) (Fin 3) R)ˣ) (hA : A = S.val * diagonal ![a, a, b] * S⁻¹.val) :
    (scalar _ a - A).adjugate = 0 := by
  have h := adjugate_eigenvalue_sub_of_diagonalization A ![a, a, b] S hA 0
  have hz : (∏ k ∈ Finset.univ.erase (0 : Fin 3), (![a, a, b] 0 - ![a, a, b] k)) = 0 :=
    Finset.prod_eq_zero (i := (1 : Fin 3)) (by decide) (sub_self a)
  rw [hz, zero_smul] at h
  exact h

private def pair : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; -Complex.I, 0]

private theorem hermitian : pair.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pair, conjTranspose_apply]

-- From just the spectra of the matrix and its deletions, all four squared coordinate moduli
-- are 1/2, without choosing phases or computing the eigenvectors of this complex matrix.
example (i j : Fin 2) (v : EuclideanSpace ℂ (Fin 2)) (h₁ : ‖v‖ = 1)
    (hv : pair *ᵥ ⇑v = hermitian.eigenvalues i • ⇑v) : ‖v j‖ ^ 2 = 1 / 2 := by
  let e := hermitian.eigenvalues
  have ht : e 0 + e 1 = 0 := by
    have h := congrArg Complex.re hermitian.trace_eq_sum_eigenvalues.symm
    simpa [e, Matrix.trace, Matrix.diag, Fin.sum_univ_two, pair] using h
  have hn (r : Fin 2) : e r ≠ 0 := by
    intro hz
    have h := hermitian.det_eq_prod_eigenvalues
    change pair.det = ∏ k, (e k : ℂ) at h
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hz])] at h
    norm_num [pair, Complex.I_sq] at h
  have hm : pair.submatrix j.succAbove j.succAbove = 0 := by
    ext x y
    fin_cases j <;> fin_cases x <;> fin_cases y <;> rfl
  have h := hermitian.eigenvector_eigenvalue_identity i j v hv h₁
  rw [(hermitian.submatrix j.succAbove).eigenvalues_eq_zero_iff.mpr hm] at h
  have hprod : (∏ r ∈ Finset.univ.erase i, (e i - e r)) = 2 * e i := by
    fin_cases i
    · change (∏ r ∈ Finset.univ.erase (0 : Fin 2), (e 0 - e r)) = 2 * e 0
      rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.prod_singleton]; linarith
    · change (∏ r ∈ Finset.univ.erase (1 : Fin 2), (e 1 - e r)) = 2 * e 1
      rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.prod_singleton]; linarith
  change ‖v j‖ ^ 2 * (∏ r ∈ Finset.univ.erase i, (e i - e r)) =
    ∏ k : Fin 1, (e i - (0 : Fin 1 → ℝ) k) at h
  simp only [hprod, Pi.zero_apply, sub_zero, Fin.prod_univ_one] at h
  apply mul_right_cancel₀ (hn i)
  linarith only [h]

end EigenvectorEigenvalueTest
