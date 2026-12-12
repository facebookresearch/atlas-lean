/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Similarity to the adjoint and Hermitian factorizations

An invertible intertwiner between a complex matrix and its adjoint need not itself be Hermitian.
Its Hermitian real and imaginary parts still intertwine. Some real linear combination of them is
invertible, since the determinant of the pencil is already nonzero at the imaginary unit.
-/

namespace Matrix

open Polynomial
open scoped ComplexStarModule

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem exists_real_pencil_unit (R S : Matrix n n ℂ) (h : IsUnit (R + Complex.I • S)) :
    ∃ t : ℝ, IsUnit (R + (t : ℂ) • S) := by
  let M : Matrix n n ℂ[X] := of fun i j ↦ C (R i j) + X * C (S i j)
  have ev (z : ℂ) : M.det.eval z = (R + z • S).det := by
    change evalRingHom z M.det = _
    rw [RingHom.map_det]; congr 1; ext i j
    change eval z (C (R i j) + X * C (S i j)) = R i j + z * S i j
    simp only [eval_add, eval_mul, eval_X, eval_C]
  by_contra! bad
  have vanish : M.det = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro _ ⟨t, rfl⟩; change M.det.eval (t : ℂ) = 0; rw [ev]
    by_contra hn
    exact bad t ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
  have zero : (R + Complex.I • S).det = 0 := by rw [← ev, vanish, eval_zero]
  exact isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp h) zero

private theorem hermitian_intertwiner {A P : Matrix n n ℂ} (hp : IsUnit P)
    (e : A * P = P * star A) :
    ∃ H : Matrix n n ℂ, IsUnit H ∧ H.IsHermitian ∧ A * H = H * star A := by
  let R : Matrix n n ℂ := ℜ P
  let S : Matrix n n ℂ := ℑ P
  have es : A * star P = star P * star A := by
    simpa only [star_mul, star_star] using (congrArg star e).symm
  have er : A * R = R * star A := by
    simp only [R, realPart_apply_coe, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, e, es]
  have ei : A * S = S * star A := by
    simp only [S, imaginaryPart_apply_coe, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul,
      e, es]
  obtain ⟨t, ht⟩ := exists_real_pencil_unit R S (by
    rwa [show R + Complex.I • S = P from realPart_add_I_smul_imaginaryPart P])
  refine ⟨R + (t : ℂ) • S, ht, ?_, ?_⟩
  · have hr : star R = R := (realPart P).property
    have hs : star S = S := (imaginaryPart P).property
    change star (R + (t : ℂ) • S) = _; simp [star_smul, hr, hs]
  · simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, er, ei]

/-- **Similarity to the adjoint by Hermitian factorization.** A complex square matrix $A$ is
similar to its conjugate transpose $A^*$ if and only if $A=HK$ with $H$ invertible Hermitian and
$K$ Hermitian. The matrix $A$, and hence the second factor, may be singular. No definiteness
of the factors is required.

Source: A. J. Bosch, *Note on the Factorization of a Square Matrix into Two Hermitian or
Symmetric Matrices*, SIAM Review 29 (1987), no. 3, 463–468,
[DOI](https://doi.org/10.1137/1029077),
[Theorem 2 and proof, p. 465](https://pure.tue.nl/ws/files/1810587/Metis198781.pdf#page=4).
Bosch states the equivalent similarity criterion for the Jordan matrix and constructs a
nonsingular first factor. The introduction (p. 463) credits earlier factorization results to
Frobenius [2]. The determinant-pencil proof here does not use Jordan form. -/
public theorem similar_conjTranspose_iff_hermitian_factors (A : Matrix n n ℂ) :
    (∃ P : (Matrix n n ℂ)ˣ, (↑P⁻¹ : Matrix n n ℂ) * A * P.val = Aᴴ) ↔
      ∃ H K : Matrix n n ℂ, IsUnit H ∧ H.IsHermitian ∧ K.IsHermitian ∧ A = H * K := by
  constructor
  · rintro ⟨P, hp⟩
    have ep : A * P.val = P.val * star A := by
      simpa only [star_eq_conjTranspose, ← Matrix.mul_assoc, Units.mul_inv, one_mul] using
        congrArg (P.val * ·) hp
    obtain ⟨H, hH, herm, inter⟩ := hermitian_intertwiner P.isUnit ep
    have det := H.isUnit_iff_isUnit_det.mp hH
    refine ⟨H, H⁻¹ * A, hH, herm, ?_, (H.mul_nonsing_inv_cancel_left A det).symm⟩
    change (H⁻¹ * A)ᴴ = H⁻¹ * A
    rw [conjTranspose_mul, herm.inv.eq]
    apply hH.mul_left_cancel
    calc H * (Aᴴ * H⁻¹) = (A * H) * H⁻¹ := by rw [← Matrix.mul_assoc, inter]; rfl
         _ = A := H.mul_nonsing_inv_cancel_right A det
         _ = H * (H⁻¹ * A) := (H.mul_nonsing_inv_cancel_left A det).symm
  · rintro ⟨H, K, hH, sh, sk, rfl⟩
    refine ⟨hH.unit, ?_⟩
    rw [conjTranspose_mul, sh.eq, sk.eq]
    change (↑hH.unit⁻¹ : Matrix n n ℂ) * (hH.unit.val * K) * hH.unit.val = _
    rw [Units.inv_mul_cancel_left, IsUnit.unit_spec]

end Matrix
