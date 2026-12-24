/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.IntegerAdditiveQuotient

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic.NormNum

/-!
# A rational subgroup of the 2-adic integers modulo the integers

A 2-adic square root of negative seven gives a class of infinite order. The
divisible quotient supplies an injective additive map from the rationals.
-/

@[expose] public section

namespace PadicInt

/-- Hensel's lemma at one gives a 2-adic square root of negative seven. -/
theorem exists_two_adic_square_eq_neg_seven : ∃ β : ℤ_[2], β ^ 2 = -7 := by
  let f : Polynomial (ℤ_[2]) := Polynomial.X ^ 2 + Polynomial.C (7 : ℤ_[2])
  have hval (z : ℤ_[2]) : f.aeval z = z ^ 2 + 7 := by simp [f]
  have hderiv : f.derivative.aeval (1 : ℤ_[2]) = 2 := by
    norm_num [f, Polynomial.derivative_X_pow]
  have hpow : (1 : ℤ_[2]) ^ 2 + 7 = (2 : ℤ_[2]) ^ 3 := by norm_num
  have htwo : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := norm_p (p := 2)
  have hnorm : ‖f.aeval (1 : ℤ_[2])‖ < ‖f.derivative.aeval (1 : ℤ_[2])‖ ^ 2 := by
    rw [hval, hpow, hderiv, norm_pow, htwo]
    norm_num
  obtain ⟨β, hβ, _⟩ := hensels_lemma hnorm
  have hsum : β ^ 2 + 7 = 0 := (hval β).symm.trans hβ
  refine ⟨β, ?_⟩
  calc
    β ^ 2 = (β ^ 2 + 7) - 7 := (add_sub_cancel_right _ _).symm
    _ = -7 := by rw [hsum, zero_sub]

/-- A 2-adic square root of negative seven has infinite order modulo the integers. -/
theorem integerQuotientMap_ne_zero_of_zsmul_square_eq_neg_seven
    (β : ℤ_[2]) (hβ : β ^ 2 = -7) (n : ℤ) (hn : n ≠ 0) :
    n • integerQuotientMap 2 β ≠ 0 := by
  intro h
  obtain ⟨z, hz⟩ := (integerQuotientMap_eq_zero_iff 2 (n • β)).mp
    ((map_zsmul (integerQuotientMap 2) n β).trans h)
  have hsq : (z : ℤ_[2]) ^ 2 = (-7 : ℤ_[2]) * (n : ℤ_[2]) ^ 2 := by
    calc
      (z : ℤ_[2]) ^ 2 = ((n : ℤ_[2]) * β) ^ 2 :=
        congrArg (fun y : ℤ_[2] => y ^ 2) (hz.trans (zsmul_eq_mul β n))
      _ = _ := by rw [mul_pow, hβ, mul_comm]
  have hsqInt : z ^ 2 = (-7 : ℤ) * n ^ 2 := by
    apply (Int.cast_injective : Function.Injective (fun m : ℤ => (m : ℤ_[2])))
    simpa only [Int.cast_pow, Int.cast_mul, Int.cast_neg, Int.cast_ofNat] using hsq
  have hn' : 0 < n ^ 2 := sq_pos_of_ne_zero hn
  have hneg : (-7 : ℤ) * n ^ 2 < 0 := mul_neg_of_neg_of_pos (by decide) hn'
  exact (not_lt_of_ge (sq_nonneg z)) (hsqInt.trans_lt hneg)

/-- The 2-adic integers modulo the integers contain a copy of the additive rationals. -/
theorem exists_two_adic_ratEmbedding :
    ∃ α : ℚ →+ IntegerAdditiveQuotient 2, Function.Injective α := by
  obtain ⟨β, hβ⟩ := exists_two_adic_square_eq_neg_seven
  obtain ⟨α, hα, _⟩ :=
    exists_ratEmbedding_of_nonTorsion 2 (integerQuotientMap 2 β)
      (integerQuotientMap_ne_zero_of_zsmul_square_eq_neg_seven β hβ)
  exact ⟨α, hα⟩

end PadicInt
