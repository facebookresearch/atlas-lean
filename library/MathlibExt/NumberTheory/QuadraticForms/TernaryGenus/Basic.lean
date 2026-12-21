/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Quadratic forms given by square matrices

For a square matrix `G` over a commutative ring, `qform G x = ∑ i, ∑ j, G i j * x i * x j` is the
value of the quadratic form of `G` at the vector `x`. This file collects the elementary
identities used by the local–global theorem for ternary forms
(`MathlibExt.NumberTheory.QuadraticForms.TernaryGenus.LocalGlobal`): change of variables, scaling,
ring homomorphisms, the explicit expansion in three variables, and integrality of rational
matrices and vectors.

## Main definitions

* `qform G x`: the value of the quadratic form of the matrix `G` at `x`; it equals Mathlib's
  `G.toQuadraticForm' x` (`qform_eq_toQuadraticForm'`), written as an explicit double sum so that
  it can be evaluated entry by entry.
* `IsIntMat M`, `IsIntVec v`: every entry of the rational matrix `M` (vector `v`) is an integer.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TernaryGenus

open Matrix

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

/-- The value `∑ i, ∑ j, G i j * x i * x j` of the quadratic form of the matrix `G` at `x`. -/
def qform (G : Matrix (Fin n) (Fin n) R) (x : Fin n → R) : R :=
  ∑ i, ∑ j, G i j * x i * x j

theorem qform_eq_dotProduct (G : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    qform G x = x ⬝ᵥ (G *ᵥ x) := by
  simp only [qform, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Change of variables: the form of `G` at `P x` is the form of `Pᵀ G P` at `x`. -/
theorem qform_mulVec (G P : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    qform G (P *ᵥ x) = qform (Pᵀ * G * P) x := by
  rw [qform_eq_dotProduct, qform_eq_dotProduct, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Pᵀ, vecMul_transpose]

/-- `qform G` is the quadratic form `G.toQuadraticForm'` of Mathlib. -/
theorem qform_eq_toQuadraticForm' (G : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    qform G x = G.toQuadraticForm' x := by
  rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply', qform_eq_dotProduct]

theorem qform_smul (G : Matrix (Fin n) (Fin n) R) (c : R) (x : Fin n → R) :
    qform G (c • x) = c ^ 2 * qform G x := by
  simp only [qform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem qform_neg (G : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    qform G (-x) = qform G x := by
  simp only [qform, Pi.neg_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem map_qform (f : R →+* S) (G : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    f (qform G x) = qform (G.map f) (fun i => f (x i)) := by
  simp [qform, map_sum, map_mul]

@[simp] theorem qform_zero (G : Matrix (Fin n) (Fin n) R) : qform G 0 = 0 := by
  simp [qform]

/-- The form at a basis vector is the diagonal entry. -/
theorem qform_single (G : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    qform G (Pi.single i 1) = G i i := by
  simp [qform, Pi.single_apply]

/-- The explicit expansion of a form in three variables. -/
theorem qform_three (G : Matrix (Fin 3) (Fin 3) R) (x : Fin 3 → R) :
    qform G x = G 0 0 * x 0 * x 0 + G 0 1 * x 0 * x 1 + G 0 2 * x 0 * x 2 +
      (G 1 0 * x 1 * x 0 + G 1 1 * x 1 * x 1 + G 1 2 * x 1 * x 2) +
      (G 2 0 * x 2 * x 0 + G 2 1 * x 2 * x 1 + G 2 2 * x 2 * x 2) := by
  simp only [qform, Fin.sum_univ_three]

/-- The integer matrix `M` viewed over `ℚ`. -/
abbrev castQ {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℤ) : Matrix (Fin m) (Fin k) ℚ :=
  M.map (Int.castRingHom ℚ)

/-- The integer vector `v` viewed over `ℚ`. -/
abbrev castV {m : ℕ} (v : Fin m → ℤ) : Fin m → ℚ := fun i => (v i : ℚ)

/-- A rational matrix all of whose entries are integers. -/
def IsIntMat {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℚ) : Prop :=
  ∃ A : Matrix (Fin m) (Fin k) ℤ, M = castQ A

/-- A rational vector all of whose entries are integers. -/
def IsIntVec {m : ℕ} (v : Fin m → ℚ) : Prop :=
  ∃ a : Fin m → ℤ, v = castV a

theorem isIntMat_castQ {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℤ) : IsIntMat (castQ A) :=
  ⟨A, rfl⟩

theorem isIntVec_cast {m : ℕ} (a : Fin m → ℤ) : IsIntVec (castV a) :=
  ⟨a, rfl⟩

theorem IsIntMat.mul {m k l : ℕ} {M : Matrix (Fin m) (Fin k) ℚ} {N : Matrix (Fin k) (Fin l) ℚ}
    (hM : IsIntMat M) (hN : IsIntMat N) : IsIntMat (M * N) := by
  obtain ⟨A, rfl⟩ := hM
  obtain ⟨B, rfl⟩ := hN
  exact ⟨A * B, (Matrix.map_mul).symm⟩

theorem IsIntMat.transpose {m k : ℕ} {M : Matrix (Fin m) (Fin k) ℚ} (hM : IsIntMat M) :
    IsIntMat Mᵀ := by
  obtain ⟨A, rfl⟩ := hM
  exact ⟨Aᵀ, (transpose_map).symm⟩

theorem IsIntMat.smul {m k : ℕ} {M : Matrix (Fin m) (Fin k) ℚ} (hM : IsIntMat M) (c : ℤ) :
    IsIntMat ((c : ℚ) • M) := by
  obtain ⟨A, rfl⟩ := hM
  exact ⟨c • A, by ext i j; simp⟩

theorem IsIntMat.mulVec {m k : ℕ} {M : Matrix (Fin m) (Fin k) ℚ} {v : Fin k → ℚ}
    (hM : IsIntMat M) (hv : IsIntVec v) : IsIntVec (M *ᵥ v) := by
  obtain ⟨A, rfl⟩ := hM
  obtain ⟨a, rfl⟩ := hv
  refine ⟨A *ᵥ a, ?_⟩
  ext i
  simp only [castQ, castV, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
    Int.cast_sum, Int.cast_mul]

theorem IsIntVec.add {m : ℕ} {v w : Fin m → ℚ} (hv : IsIntVec v) (hw : IsIntVec w) :
    IsIntVec (v + w) := by
  obtain ⟨a, rfl⟩ := hv
  obtain ⟨b, rfl⟩ := hw
  exact ⟨a + b, by ext i; simp [castV]⟩

theorem IsIntVec.smul {m : ℕ} {v : Fin m → ℚ} (hv : IsIntVec v) (c : ℤ) :
    IsIntVec ((c : ℚ) • v) := by
  obtain ⟨a, rfl⟩ := hv
  exact ⟨c • a, by ext i; simp [castV]⟩

theorem isIntMat_one {m : ℕ} : IsIntMat (1 : Matrix (Fin m) (Fin m) ℚ) :=
  ⟨1, by simp⟩

/-- The form of a rational matrix with integer entries at an integer vector is the cast of the
integer value. -/
theorem qform_castQ (A : Matrix (Fin n) (Fin n) ℤ) (a : Fin n → ℤ) :
    qform (castQ A) (castV a) = ((qform A a : ℤ) : ℚ) := by
  rw [show ((qform A a : ℤ) : ℚ) = Int.castRingHom ℚ (qform A a) from rfl, map_qform]
  rfl

end MathlibExt.NumberTheory.TernaryGenus
