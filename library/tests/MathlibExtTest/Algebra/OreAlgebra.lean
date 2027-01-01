/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.OreAlgebra
import Mathlib.Data.Rat.Init
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Localization.FractionRing

/-! Instances of multivariable Ore algebras. -/

namespace OreAlgebraTest

section Coefficients

open OreAlgebra

-- The two coefficient rings of interest over a field `K` of characteristic `0`: the polynomial
-- ring `K[x₁, …, xᵣ]` and its fraction field.
variable {K : Type*} [Field K] [CharZero K] {r s : ℕ}

example (D : OreOperators K (MvPolynomial (Fin r) K) s) (P : OreAlgebra D) :
    ∃! c : (Fin s → ℕ) →₀ MvPolynomial (Fin r) K,
      P = c.sum fun α a => C D a * (List.ofFn fun i => X D i ^ α i).prod :=
  existsUnique_normalForm D P

example (D : OreOperators K (FractionRing (MvPolynomial (Fin r) K)) s) (P : OreAlgebra D) :
    ∃! c : (Fin s → ℕ) →₀ FractionRing (MvPolynomial (Fin r) K),
      P = c.sum fun α a => C D a * (List.ofFn fun i => X D i ^ α i).prod :=
  existsUnique_normalForm D P

example (D : OreOperators K (FractionRing (MvPolynomial (Fin r) K)) s) :
    IsDomain (OreAlgebra D) := inferInstance

end Coefficients

section Iterated

open OreAlgebra

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A]

-- Without operators the algebra is `A`, with one it is the Ore extension `A[∂₁; σ₁, δ₁]`, and with
-- two it is an Ore extension of that extension.
example (D : OreOperators K A 0) : OreAlgebra D = A := rfl

example (D : OreOperators K A 1) :
    OreAlgebra D = OreExtension A (D.σ 0 : A →+* A) (D.δ 0) := rfl

example (D : OreOperators K A 2) :
    OreAlgebra D = OreExtension D.Adjoin (D.tail.σ 0 : D.Adjoin →+* D.Adjoin) (D.tail.δ 0) := rfl

-- The extended maps `σ₂` and `δ₂` send `∂₁` to `∂₁` and to `0`.
example (D : OreOperators K A 2) : D.tail.σ 0 D.adjoinX = D.adjoinX := D.tail_σ_adjoinX 0

example (D : OreOperators K A 2) : D.tail.δ 0 D.adjoinX = 0 := D.tail_δ_adjoinX 0

-- The monomials `∂₁ ∂₂` and `∂₂ ∂₁` agree, and scalars are central.
example (D : OreOperators K A 2) : X D 0 * X D 1 = X D 1 * X D 0 := X_mul_X D 0 1

example (D : OreOperators K A 2) (c : K) (P : OreAlgebra D) :
    algebraMap K _ c * P = P * algebraMap K _ c := Algebra.commutes c P

end Iterated

section DifferentialShift

open OreAlgebra

-- `ℚ[x, n]⟨Dₓ, Sₙ⟩`.
private noncomputable abbrev family := OreOperators.differentialShift ℚ

example : X family 0 * C family (MvPolynomial.X 0) = C family (MvPolynomial.X 0) * X family 0 + 1 :=
  (differentialShift_relations ℚ).1

example : X family 1 * C family (MvPolynomial.X 1) =
    (C family (MvPolynomial.X 1) + 1) * X family 1 :=
  (differentialShift_relations ℚ).2.1

-- The algebra is not commutative.
example : X family 0 * C family (MvPolynomial.X 0) ≠ C family (MvPolynomial.X 0) * X family 0 := by
  rw [(differentialShift_relations ℚ).1]
  intro h
  simp at h

end DifferentialShift

section QShift

open OreAlgebra

-- `ℚ(q)[x, y]⟨Qₓ, Q_y⟩`, over the field of rational functions in `q`.
private noncomputable abbrev qFamily :=
  OreOperators.qShift (K := RatFunc ℚ) (q := RatFunc.X) RatFunc.X_ne_zero 2

example : X qFamily 0 * C qFamily (MvPolynomial.X 0) =
    (RatFunc.X : RatFunc ℚ) • (C qFamily (MvPolynomial.X 0) * X qFamily 0) :=
  (qShift_relations RatFunc.X_ne_zero 2).1 0

example : X qFamily 0 * C qFamily (MvPolynomial.X 1) = C qFamily (MvPolynomial.X 1) * X qFamily 0 :=
  (qShift_relations RatFunc.X_ne_zero 2).2.1 0 1 (by decide)

end QShift

section QDerivative

open Polynomial (C X)

-- The dilation and the `q`-derivative of `ℚ[x]` for `q = 2` do not commute, and still form a family
-- of one pair, whose operator satisfies `∂ x = 2 x ∂ + 1`.
private noncomputable abbrev derFamily : OreOperators ℚ (Polynomial ℚ) 1 :=
  OreOperators.qDerivative (q := 2) (by norm_num) (by norm_num)

example (f : Polynomial ℚ) :
    derFamily.δ 0 (derFamily.σ 0 f) = (2 : ℚ) • derFamily.σ 0 (derFamily.δ 0 f) :=
  (OreOperators.qDerivative_dilation _ _).2.2.1 f

example : derFamily.δ 0 (derFamily.σ 0 X) ≠ derFamily.σ 0 (derFamily.δ 0 X) :=
  (OreOperators.qDerivative_dilation _ _).2.2.2

example : OreAlgebra.X derFamily 0 * OreAlgebra.C derFamily X =
    OreAlgebra.C derFamily (C 2 * X) * OreAlgebra.X derFamily 0 + 1 := by
  obtain ⟨hσ, hδ, -⟩ := OreOperators.qDerivative_dilation (K := ℚ) (q := 2) (by norm_num)
    (by norm_num)
  have h1 : derFamily.δ 0 X = 1 :=
    OreOperators.eq_of_C_sub_one_mul_X_mul_eq (q := (2 : ℚ)) (by norm_num) <|
      (hδ X).trans (by simp; ring)
  rw [OreAlgebra.X_mul_C, hσ, h1, map_one, Polynomial.X_comp]

end QDerivative

end OreAlgebraTest
