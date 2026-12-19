/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import MathlibExt.LinearAlgebra.Matrix.JordanBlock
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Complex
import MathlibExt.LinearAlgebra.Matrix.JordanNormalForm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Real Jordan blocks

A pair of conjugate complex eigenvalues `a ± b I` is represented over the reals by the
matrix of multiplication by `a + b I` on the ordered real coordinates of `ℂ`. A chain of
such pairs has this matrix on the block diagonal and identity matrices on the first block
superdiagonal.
-/

@[expose] public section

open scoped Kronecker

namespace MathlibExt.LinearAlgebra.Matrix.RealJordanForm

open JordanNormalFormWanted (jordanBlock)

/-- The real matrix for multiplication by `a + b I`, in real and imaginary coordinates. -/
def complexPair (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a, -b; b, a]

/-- The explicit real block is the matrix of left multiplication by `a + b I` in the
ordered real basis `(1, I)` of `ℂ`. -/
theorem complexPair_eq_leftMulMatrix (a b : ℝ) :
    complexPair a b = Algebra.leftMulMatrix Complex.basisOneI (⟨a, b⟩ : ℂ) := by
  simpa only [complexPair] using (Algebra.leftMulMatrix_complex (⟨a, b⟩ : ℂ)).symm

/-- A real Jordan block for a chain of `k` conjugate pairs. The matrix has `complexPair a b`
on each diagonal block, `I₂` on the first block superdiagonal, and zeros elsewhere. The index
`(i, j)` selects coordinate `j` in the `i`-th pair. Positivity of `b` is a convention for the
normal form, not a requirement for constructing the matrix. -/
noncomputable def realJordanBlock (k : ℕ) (a b : ℝ) :
    Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℝ :=
  (1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ complexPair a b + jordanBlock k 0 ⊗ₖ 1

/-- A real Jordan block has `complexPair a b` on the block diagonal, identity on the
first block superdiagonal, and zero in every other block. -/
theorem realJordanBlock_apply (k : ℕ) (a b : ℝ) (i j : Fin k) (p q : Fin 2) :
    realJordanBlock k a b (i, p) (j, q) =
      if i = j then complexPair a b p q
      else if i.val + 1 = j.val then (1 : Matrix (Fin 2) (Fin 2) ℝ) p q else 0 := by
  by_cases hij : i = j
  · subst j
    simp [realJordanBlock, Matrix.one_apply, jordanBlock]
  · by_cases hs : i.val + 1 = j.val
    · simp [realJordanBlock, Matrix.one_apply, jordanBlock, hij, hs]
    · simp [realJordanBlock, Matrix.one_apply, jordanBlock, hij, hs]

/-- The complex change of coordinates with columns `(1, -I)` and `(1, I)`. They are
ordered to match the eigenvalues `a + b I` and `a - b I`, respectively. -/
def complexPairEigenbasis : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 1; -Complex.I, Complex.I]

/-- The two complex eigenvector columns form a basis independently of `a` and `b`. -/
theorem isUnit_complexPairEigenbasis : IsUnit complexPairEigenbasis := by
  have hdet : complexPairEigenbasis.det = 2 * Complex.I := by
    rw [complexPairEigenbasis, Matrix.det_fin_two_of]
    ring
  rw [Matrix.isUnit_iff_isUnit_det, hdet, isUnit_iff_ne_zero]
  exact mul_ne_zero (by norm_num) Complex.I_ne_zero

/-- After extending scalars to `ℂ`, the real two-dimensional block is diagonal in the
basis with columns `(1, -I)` and `(1, I)`. -/
theorem complexPair_mul_eigenbasis (a b : ℝ) :
    (complexPair a b).map Complex.ofRealHom * complexPairEigenbasis =
      complexPairEigenbasis * Matrix.diagonal ![(a : ℂ) + b * Complex.I, a - b * Complex.I] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexPair, complexPairEigenbasis, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, mul_add, mul_sub] <;>
    ring_nf <;> simp [Complex.I_sq]

private theorem diagonal_pair_add_shift (k : ℕ) (μ : Fin 2 → ℂ) :
    (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Matrix.diagonal μ + jordanBlock k 0 ⊗ₖ 1 =
      Matrix.blockDiagonal (fun q => jordanBlock k (μ q)) := by
  ext ⟨i, p⟩ ⟨j, q⟩
  simp only [Matrix.add_apply, Matrix.kronecker_apply, Matrix.blockDiagonal_apply',
    Matrix.one_apply, Matrix.diagonal_apply]
  split_ifs <;> simp_all [jordanBlock]

/-- Extending scalars to `ℂ` splits the entire real block into ordinary Jordan blocks
of the same chain length at `a + b I` and `a - b I`. -/
theorem realJordanBlock_complex_split (k : ℕ) (a b : ℝ) :
    ∃ P : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℂ, IsUnit P ∧
      (realJordanBlock k a b).map Complex.ofRealHom * P =
        P * Matrix.blockDiagonal (fun q =>
          jordanBlock k (![(a : ℂ) + b * Complex.I, a - b * Complex.I] q)) := by
  refine ⟨(1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ complexPairEigenbasis, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul]
    have hdet :=
      (Matrix.isUnit_iff_isUnit_det complexPairEigenbasis).mp isUnit_complexPairEigenbasis
    exact hdet.pow _
  · have hmap : (realJordanBlock k a b).map Complex.ofRealHom =
        (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (complexPair a b).map Complex.ofRealHom +
          jordanBlock k 0 ⊗ₖ 1 := by
      ext ⟨i, p⟩ ⟨j, q⟩
      simp only [realJordanBlock, Matrix.map_apply, Matrix.add_apply, Matrix.kronecker_apply,
        map_add, map_mul, jordanBlock, Matrix.one_apply]
      split_ifs <;> simp
    rw [hmap, ← diagonal_pair_add_shift]
    simp only [add_mul, mul_add, ← Matrix.mul_kronecker_mul, one_mul, mul_one,
      complexPair_mul_eigenbasis]

/-- A complex Jordan form of the complexification, with strictly positive block sizes. -/
def IsComplexForm {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (size : Fin r → ℕ)
    (root : Fin r → ℂ) : Prop :=
  (∀ i, 0 < size i) ∧
    ∃ (e : (Σ i, Fin (size i)) ≃ Fin n) (P : (Matrix (Fin n) (Fin n) ℂ)ˣ),
      A.map Complex.ofRealHom * P.val =
        P.val * Matrix.reindex e e (Matrix.blockDiagonal' fun i => jordanBlock (size i) (root i))

/-- Every real square matrix has a complex Jordan form after extension of scalars to `ℂ`. -/
theorem exists_complexForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (r : ℕ) (size : Fin r → ℕ) (root : Fin r → ℂ), IsComplexForm A size root := by
  obtain ⟨r, size, root, P, e, hsize, hP, h⟩ :=
    JordanNormalFormWanted.exists_jordan_normal_form_of_splits
      (A.map Complex.ofRealHom) (IsAlgClosed.splits _)
  obtain ⟨U, rfl⟩ := hP
  refine ⟨r, size, root, hsize, e, U, ?_⟩
  have hInv : U.val⁻¹ * U.val = 1 :=
    Matrix.nonsing_inv_mul (A := U.val) (Matrix.isUnits_det_units U)
  rw [h, mul_assoc, hInv, mul_one]

end MathlibExt.LinearAlgebra.Matrix.RealJordanForm
