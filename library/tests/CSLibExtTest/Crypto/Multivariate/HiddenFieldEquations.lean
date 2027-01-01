/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Multivariate.HiddenFieldEquations
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Tests for the Hidden Field Equations (HFE) trapdoor

The monomial $X^{q^0 + q^1}$ and the constant polynomials are HFE polynomials. Over the field
$\mathbb{F}_4$ with four elements, seen as $\mathbb{F}_2^2$, the central map of $X^3$ is quadratic.
For a constant central polynomial the trapdoor inversion outputs every point at the one value the
public map takes, and nothing elsewhere.
-/

namespace CSLibExtTest.Crypto.Multivariate.HiddenFieldEquations

open Cslib.Crypto.Multivariate.HFE Polynomial

/-- The constant polynomial $\gamma$ is an HFE polynomial for all $q$, $n$ and $D$. -/
theorem isHFEPolynomial_C {R : Type*} [Semiring R] (q n D : ℕ) (γ : R) :
    IsHFEPolynomial q n D (C γ) :=
  ⟨0, 0, γ, by simp⟩

/-- For $q = 2$ and $n = 2$, the monomial $X^3 = X^{q^0 + q^1}$ is an HFE polynomial for the degree
bound $3$. -/
theorem isHFEPolynomial_X_pow_three {R : Type*} [Semiring R] :
    IsHFEPolynomial 2 2 3 (X ^ 3 : R[X]) := by
  refine ⟨fun i j => if i = 0 ∧ j = 1 then 1 else 0, 0, 0, ?_⟩
  simp only [Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]
  simp

/-- So $X^3$ has degree at most $3$. -/
example {R : Type*} [Semiring R] : (X ^ 3 : R[X]).natDegree ≤ 3 :=
  isHFEPolynomial_X_pow_three.natDegree_le

/-- A $\mathbb{F}_2$-linear isomorphism from $\mathbb{F}_2^2$ to the field with four elements. -/
noncomputable def φ : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] GaloisField 2 2 :=
  (Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 2)
    (GaloisField.finrank 2 two_ne_zero)).equivFun.symm

/-- The central map of $X^3$ on $\mathbb{F}_2^2$ is the evaluation of a quadratic map. -/
example : ∃ P : MultivariateQuadratic.QuadraticMap (ZMod 2) 2 2,
    MultivariateQuadratic.evaluate P = centralMap φ (X ^ 3) := by
  refine exists_quadraticMap_evaluate_eq_centralMap φ (D := 3) ?_
  rw [ZMod.card]
  exact isHFEPolynomial_X_pow_three

/-- A secret key with a constant central polynomial $\gamma$ and $S = T = \mathrm{id}$. -/
noncomputable def constKey (γ : GaloisField 2 2) : SecretKey (ZMod 2) (GaloisField 2 2) 2 3 where
  F := C γ
  isHFEPolynomial_F := isHFEPolynomial_C _ _ _ γ
  S := AffineEquiv.refl _ _
  T := AffineEquiv.refl _ _

/-- With a constant central polynomial $\gamma$, the trapdoor inversion at $\varphi^{-1}(\gamma)$
outputs every point: every point of $L$ solves $F(X) = \gamma$. -/
example (γ : GaloisField 2 2) (x : Fin 2 → ZMod 2) :
    x ∈ (constKey γ).invert φ (φ.symm γ) := by
  rw [SecretKey.mem_invert_iff]
  simp [SecretKey.publicMap, centralMap, constKey]

/-- With a constant central polynomial $\gamma$, the trapdoor inversion at any other point outputs
nothing. -/
example (γ : GaloisField 2 2) (x y : Fin 2 → ZMod 2) (hy : y ≠ φ.symm γ) :
    x ∉ (constKey γ).invert φ y := by
  rw [SecretKey.mem_invert_iff]
  simpa [SecretKey.publicMap, centralMap, constKey, eq_comm] using hy

/-- For $n = 2 \ge 1$ and $D = 3 \ge 2$, the specialization to HFE's parameters gives the
correctness of the trapdoor inversion. -/
example (γ : GaloisField 2 2) :
    ∀ x y : Fin 2 → ZMod 2, x ∈ (constKey γ).invert φ y ↔ (constKey γ).publicMap φ x = y :=
  (SecretKey.trapdoor_spec φ (by norm_num) (by norm_num) (constKey γ)).2.2.2

end CSLibExtTest.Crypto.Multivariate.HiddenFieldEquations
