/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Curve.ClassNumber

/-!
# Tests for the class number of a curve over a finite field
-/

set_option autoImplicit false

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Finite K] [Field F] [Algebra K F] [IsCurveOver K F]

-- A divisor `C` with `ℓ(C) = 1` is linearly equivalent to exactly one effective divisor.
example (hC : ConstantsAreBase K F) {C : Divisor K F} (h : ell C = 1) :
    Nat.card (LinSys C) = 1 := by
  have hcard := card_linSys hC C
  have hq : 1 < Nat.card K := Finite.one_lt_card
  rw [h, pow_one] at hcard
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hq) (by omega)

variable [Algebra.EssFiniteType K F]

-- Boundary case `n = 2 g - 1`: in genus `1`, there are as many effective divisors of degree `1` as
-- divisor classes of degree `0`.
example (hC : ConstantsAreBase K F) (hD₁ : ∃ D : Divisor K F, Divisor.degree D = 1)
    (hg : genusFF K F = 1) :
    Nat.card {D : Divisor K F // 0 ≤ D ∧ Divisor.degree D = 1} = Nat.card (Pic0 K F) := by
  have h := card_sub_one_mul_card_effective hC (n := 1) (mod_cast hD₁) (by omega)
  rw [hg, Nat.add_sub_cancel, pow_one, mul_comm, Nat.cast_one] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt Finite.one_lt_card) h

-- In genus `0`, a curve with a divisor of degree `1` has class number `1`.
private theorem card_pic0_eq_one (hC : ConstantsAreBase K F)
    (hD₁ : ∃ D : Divisor K F, Divisor.degree D = 1) (hg : genusFF K F = 0) :
    Nat.card (Pic0 K F) = 1 := by
  obtain ⟨L, hdeg, h0, h1, -, -⟩ := exists_LPolynomial_of_finite hC hD₁
  rw [hg, mul_zero, Nat.le_zero] at hdeg
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, h0, map_one, Polynomial.eval_one] at h1
  exact_mod_cast h1.symm

-- So it has `(q ^ (n + 1) - 1) / (q - 1)` effective divisors of degree `n`, for every `n`.
example (hC : ConstantsAreBase K F) (hD₁ : ∃ D : Divisor K F, Divisor.degree D = 1)
    (hg : genusFF K F = 0) (n : ℕ) :
    (Nat.card K - 1) * Nat.card {D : Divisor K F // 0 ≤ D ∧ Divisor.degree D = (n : ℤ)} =
      Nat.card K ^ (n + 1) - 1 := by
  obtain ⟨D, hD⟩ := hD₁
  rw [card_sub_one_mul_card_effective hC ⟨n • D, by simp [hD]⟩ (by omega),
    card_pic0_eq_one hC ⟨D, hD⟩ hg, hg, one_mul, Nat.sub_zero]

end AlgebraicCurve
