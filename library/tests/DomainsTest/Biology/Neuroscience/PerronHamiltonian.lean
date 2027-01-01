/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.PerronHamiltonian

/-!
# Tests for the Perron-eigenvalue Hamiltonian

Examples of `perron_eigenvalue`, `det_eq_perronEigenvalue_mul` and `otherEigenvalueProd_pos` for
the generator `!![-1, 1; 1, -1]` of the two-state chain with both rates `1`: the normalized positive
eigenvector of the generator plus any diagonal matrix, the Perron eigenvalue `0` of the generator,
its negative second eigenvalue (the sign condition for `d = 2`), and the determinant of the
generator plus any diagonal matrix as its Perron eigenvalue times its other eigenvalue. In size
`0`, the product `0` of the other eigenvalues. In size `1`, with `A(z) = 0` and `D(z) = (z)`: the
Perron eigenvalue `z`, the product `1` of the other eigenvalues, and `hasFDerivAt_det` at
`z = 0`.
-/

open Set Domains.Biology.Neuroscience.PerronHamiltonian MetaMathlibExt.Matrix
open scoped Matrix

namespace DomainsTest.Biology.Neuroscience.PerronHamiltonian

/-- The generator of the two-state chain with both rates equal to `1`. -/
def twoState : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 1, -1]

theorem twoState_offDiag : ∀ i j, i ≠ j → 0 ≤ twoState i j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [twoState] at hij ⊢

theorem twoState_irreducible : IsSupportIrreducible twoState :=
  IsSupportIrreducible.of_forall_ne_zero fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp [twoState] at hij ⊢

-- For every diagonal `D`, the matrix `twoState + D` has a positive eigenvector with entries summing
-- to `1`, whose eigenvalue is the Perron eigenvalue.
example (δ : Fin 2 → ℝ) : ∃ q : Fin 2 → ℝ, (∀ i, 0 < q i) ∧ ∑ i, q i = 1 ∧
    (twoState + Matrix.diagonal δ) *ᵥ q = perronEigenvalue (twoState + Matrix.diagonal δ) • q := by
  obtain ⟨q, hq, hs, hMq, -⟩ := perron_eigenvalue twoState_offDiag twoState_irreducible δ rfl
  exact ⟨q, hq, hs, hMq⟩

-- The vector `(1, 1)` is a positive eigenvector of the generator for the eigenvalue `0`, so the
-- Perron eigenvalue of the generator is `0`.
theorem perronEigenvalue_twoState : perronEigenvalue twoState = 0 := by
  obtain ⟨q, -, -, -, h2, -⟩ := perron_eigenvalue twoState_offDiag twoState_irreducible 0
    (M := twoState) (by simp)
  refine ((h2 0 (fun _ => 1) (fun _ => one_pos) ?_).1).symm
  ext i
  fin_cases i <;> simp [twoState, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- The other eigenvalue of the generator is negative: the sign condition for `d = 2`.
example : otherEigenvalueProd twoState < 0 := by
  have := (otherEigenvalueProd_pos twoState_offDiag twoState_irreducible 0 (M := twoState)
    (by simp) perronEigenvalue_twoState).1
  simp only [Fintype.card_fin, Nat.add_one_sub_one, pow_one, neg_mul, one_mul,
    Left.neg_pos_iff] at this
  exact this

-- For every diagonal `D`, the determinant of `twoState + D` is its Perron eigenvalue times its
-- other eigenvalue.
example (δ : Fin 2 → ℝ) :
    (twoState + Matrix.diagonal δ).det = perronEigenvalue (twoState + Matrix.diagonal δ) *
      otherEigenvalueProd (twoState + Matrix.diagonal δ) := by
  obtain ⟨-, -, -, -, -, -, hmult, -⟩ :=
    perron_eigenvalue twoState_offDiag twoState_irreducible δ rfl
  apply det_eq_perronEigenvalue_mul
  exact (Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero).1
    (by rw [hmult]; exact one_pos)

-- In size `0` the product of the other eigenvalues is `0`, as the convention says.
example (M : Matrix (Fin 0) (Fin 0) ℝ) : otherEigenvalueProd M = 0 := by
  rw [otherEigenvalueProd_eq, Matrix.charpoly_isEmpty,
    (Polynomial.divByMonic_eq_zero_iff (Polynomial.monic_X_sub_C _)).2
      (by rw [Polynomial.degree_one, Polynomial.degree_X_sub_C]; norm_num)]
  simp

-- In size `1`, with `A(z) = 0` and `D(z) = (z)` for `z ∈ ℝ`, the Perron eigenvalue of
-- `A(z) + D(z)` is `z`.
theorem perronEigenvalue_oneByOne (z : ℝ) :
    perronEigenvalue ((0 : Matrix (Fin 1) (Fin 1) ℝ) + Matrix.diagonal fun _ => z) = z := by
  obtain ⟨q, -, -, -, h2, -⟩ := perron_eigenvalue (A := (0 : Matrix (Fin 1) (Fin 1) ℝ))
    (fun _ _ _ => le_rfl)
    (IsSupportIrreducible.of_forall_ne_zero fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ => z) rfl
  refine ((h2 z (fun _ => 1) (fun _ => one_pos) ?_).1).symm
  ext i
  fin_cases i
  simp [Matrix.mulVec, dotProduct]

-- In size `1` the product of the other eigenvalues is the empty product `1`, so `c = τ⁻¹`.
example (a : ℝ) :
    otherEigenvalueProd ((0 : Matrix (Fin 1) (Fin 1) ℝ) + Matrix.diagonal fun _ => a) = 1 := by
  have h := Polynomial.mul_divByMonic_cancel_left (1 : Polynomial ℝ)
    (Polynomial.monic_X_sub_C a)
  rw [mul_one] at h
  rw [otherEigenvalueProd_eq, perronEigenvalue_oneByOne, zero_add, Matrix.charpoly_diagonal,
    Fin.prod_univ_one, h]
  simp

-- In size `1`, with `A(z) = 0` and `D(z) = (z)`, the derivative at `0` of the determinant
-- Hamiltonian `τ⁻¹ det (A(z) + D(z)) = τ⁻¹ z` is `c(0)` times the derivative of `H(z) = z`.
example (τ : ℝ) : HasFDerivAt
    (fun z : ℝ => τ⁻¹ * ((0 : Matrix (Fin 1) (Fin 1) ℝ) + Matrix.diagonal fun _ => z).det)
    ((τ⁻¹ * otherEigenvalueProd ((0 : Matrix (Fin 1) (Fin 1) ℝ) + Matrix.diagonal fun _ => 0)) •
      ContinuousLinearMap.id ℝ ℝ) 0 := by
  refine hasFDerivAt_det (A := fun _ => 0) (δ := fun z _ => z) (fun _ _ _ _ => le_rfl)
    (fun _ => IsSupportIrreducible.of_forall_ne_zero fun i j hij =>
      absurd (Subsingleton.elim i j) hij)
    (continuous_const.add
      (Continuous.matrix_diagonal (continuous_pi fun _ => continuous_id))).continuousAt
    ?_ (perronEigenvalue_oneByOne 0) τ
  simp only [perronEigenvalue_oneByOne]
  exact hasFDerivAt_id 0

end DomainsTest.Biology.Neuroscience.PerronHamiltonian
