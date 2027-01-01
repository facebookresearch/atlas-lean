/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Polynomial.PlaneAffineCosetReps
import Mathlib.Tactic.FinCases

/-!
# Tests for left coset representatives in the affine subgroup of plane automorphisms

The examples check two representative pairs, that the swap `(y, x)` lies in `A` and not in `C`,
the unique representatives in the cosets of the identity and of the swap, and `C ≤ A`.
-/

namespace MathlibExt.Algebra.Polynomial.PlaneAutomorphism

open MvPolynomial

variable {K : Type*} [Field K]

/-- The swap `(y, x)` of the two variables, as an algebra map. -/
private noncomputable def swapHom : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![X 1, X 0]

private theorem swapHom_comp : (swapHom (K := K)).comp swapHom = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [swapHom]

/-- The swap `(y, x)` of the two variables, as a plane automorphism. -/
private noncomputable def swap : PlaneAut K :=
  AlgEquiv.ofAlgHom swapHom swapHom swapHom_comp swapHom_comp

private theorem swap_X0 : swap (K := K) (X 0) = X 1 := by
  simp [swap, swapHom]

private theorem swap_X1 : swap (K := K) (X 1) = X 0 := by
  simp [swap, swapHom]

/-- The identity has the pair `(x, y)`, the first representative pair. -/
example : imagePair (1 : PlaneAut K) ∈ affineCosetReps K := by
  rw [mem_affineCosetReps_iff, imagePair_apply]
  exact Or.inl rfl

/-- The pair `(y, x + 5 y)` is a representative pair. -/
example : ((X 1, X 0 + C 5 * X 1) : MvPolynomial (Fin 2) K × MvPolynomial (Fin 2) K) ∈
    affineCosetReps K :=
  mem_affineCosetReps_iff.2 (Or.inr ⟨5, rfl⟩)

/-- The swap is affine, with linear part `(0 1; 1 0)` of determinant `-1`. -/
private theorem swap_mem : swap (K := K) ∈ affineSubgroup K :=
  mem_affineSubgroup_iff.2 ⟨0, 1, 1, 0, 0, 0, by norm_num, by simp [swap_X0], by simp [swap_X1]⟩

/-- The swap is not in `C`. -/
example : swap (K := K) ∉ affineSecondInY K := by
  rw [mem_affineSecondInY_iff, swap_X1, X_mem_supported]
  simp

/-- In the coset `C` of the identity, the only automorphism with a representative pair is the
identity. -/
example (ρ : PlaneAut K)
    (hρ : (∃ γ ∈ affineSecondInY K, ρ = 1 * γ) ∧ imagePair ρ ∈ affineCosetReps K) : ρ = 1 :=
  (existsUnique_affineCosetRep (affineSubgroup K).one_mem).unique hρ
    ⟨⟨1, (affineSecondInY K).one_mem, by simp⟩,
      by rw [mem_affineCosetReps_iff, imagePair_apply]; exact Or.inl rfl⟩

/-- In the coset of the swap, the only automorphism with a representative pair is the swap, whose
pair is `(y, x + 0 y)`. -/
example (ρ : PlaneAut K)
    (hρ : (∃ γ ∈ affineSecondInY K, ρ = swap * γ) ∧ imagePair ρ ∈ affineCosetReps K) :
    ρ = swap :=
  (existsUnique_affineCosetRep swap_mem).unique hρ
    ⟨⟨1, (affineSecondInY K).one_mem, by simp⟩,
      by rw [mem_affineCosetReps_iff, imagePair_apply, swap_X0, swap_X1]; exact Or.inr ⟨0, by simp⟩⟩

/-- The identity is not in the coset of the swap. -/
example : ¬ ∃ γ ∈ affineSecondInY K, (1 : PlaneAut K) = swap * γ := by
  intro h
  have h1 : (1 : PlaneAut K) = swap :=
    (existsUnique_affineCosetRep swap_mem).unique
      ⟨h, by rw [mem_affineCosetReps_iff, imagePair_apply]; exact Or.inl rfl⟩
      ⟨⟨1, (affineSecondInY K).one_mem, by simp⟩,
        by
          rw [mem_affineCosetReps_iff, imagePair_apply, swap_X0, swap_X1]
          exact Or.inr ⟨0, by simp⟩⟩
  have := congrArg (fun φ : PlaneAut K => φ (X 0)) h1
  simp only [AlgEquiv.one_apply, swap_X0] at this
  exact absurd this (by
    intro h
    have := congrArg (fun p : MvPolynomial (Fin 2) K => p.coeff (Finsupp.single 0 1)) h
    simp [coeff_X, Finsupp.single_eq_single_iff] at this)

/-- `C` lies in `A`. -/
example (φ : PlaneAut K) (h : φ ∈ affineSecondInY K) : φ ∈ affineSubgroup K :=
  affineSecondInY_le h

end MathlibExt.Algebra.Polynomial.PlaneAutomorphism
