/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Curve.EffectiveDivisorsFiniteField

/-! # Tests for effective divisors and divisor classes over a finite field -/

@[expose] public section

namespace AlgebraicCurve.EffectiveDivisorsFiniteFieldTest

open Polynomial

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [Algebra.EssFiniteType K F]
  [IsCurveOver K F]

-- `finite_pic0` discharges the hypothesis `hPic` of the existence of the `L`-polynomial.
example [Finite K] (hC : ConstantsAreBase K F)
    (hRR : ∃ W : Divisor K F, ∀ D : Divisor K F,
      (ell D : ℤ) - (ell (W - D) : ℤ) = Divisor.degree D + 1 - (genusFF K F : ℤ))
    (hD₁ : ∃ D : Divisor K F, Divisor.degree D = 1) :
    ∃ L : ℤ[X], L.natDegree ≤ 2 * genusFF K F ∧ L.coeff 0 = 1 := by
  obtain ⟨L, h1, h2, -⟩ :=
    exists_LPolynomial_of_finite_of_riemannRoch K F hC hRR (finite_pic0 K F) hD₁
  exact ⟨L, h1, h2⟩

-- Places of arbitrarily large degree: infinitely many places, finitely many of degree at most `d`.
example [Finite K] (d : ℕ) : ∃ v : Place K F, d < v.deg := by
  have := infinite_place K F
  obtain ⟨v, hv⟩ := (Place.finite_setOf_deg_le K F d).infinite_compl.nonempty
  exact ⟨v, not_le.mp hv⟩

-- The effective divisors of one degree form a finite set.
example [Finite K] (d : ℤ) : {D : Divisor K F | 0 ≤ D ∧ Divisor.degree D = d}.Finite :=
  (Divisor.finite_setOf_effective_degree_le K F d).subset fun _ hD => ⟨hD.1, hD.2.le⟩

-- Both bounds along the multiples of the degree of a place.
example [Finite K] (P : Place K F) : ∃ B C : ℕ, ∀ j : ℕ,
    Nat.card K ^ (j * P.deg) ≤
        B * Nat.card {D : Divisor K F // 0 ≤ D ∧ Divisor.degree D = (j * P.deg : ℕ)} ∧
      Nat.card {D : Divisor K F // 0 ≤ D ∧ Divisor.degree D = (j * P.deg : ℕ)} ≤
        C * Nat.card K ^ (j * P.deg) := by
  obtain ⟨B, hB⟩ := Divisor.exists_pow_le_mul_natCard_effective K F
  obtain ⟨C, hC⟩ := Divisor.exists_natCard_effective_le K F
  exact ⟨B, C, fun j => ⟨hB _ (Finsupp.single P (j : ℤ))
    (Finsupp.single_nonneg.mpr (Int.natCast_nonneg j)) (by simp), hC _⟩⟩

-- A positive multiple of the difference of two places of the same degree is the divisor of a
-- function.
example [Finite K] (P Q : Place K F) (h : P.deg = Q.deg) : ∃ n : ℕ, 0 < n ∧
    Divisor.IsPrincipal (n • (Finsupp.single P 1 - Finsupp.single Q 1 : Divisor K F)) := by
  obtain ⟨n, hn, hn'⟩ := Divisor.exists_nsmul_isPrincipal K F
  exact ⟨n, hn, hn' _ (by simp [h])⟩

end AlgebraicCurve.EffectiveDivisorsFiniteFieldTest
