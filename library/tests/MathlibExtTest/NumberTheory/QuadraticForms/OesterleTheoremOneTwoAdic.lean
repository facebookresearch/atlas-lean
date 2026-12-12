/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.OesterleTheoremOneTwoAdic
public import MathlibExtTest.NumberTheory.QuadraticForms.GenusTwoRank

/-!
# Tests for Oesterlé's 2-adic consequences of Théorème 1
-/

set_option autoImplicit false

@[expose] public section

namespace OesterleTheoremOneTwoAdicTest

open MetaMathlibExt

/-- The fourth implication: `h(D) ≡ 8 mod 16` gives `log |D| ≤ 36 C h(D)`. -/
example {D : ℤ}
    (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant D)
    {C : ℝ}
    (hC : (∏ p ∈ D.natAbs.primeFactors.erase (D.natAbs.primeFactors.sup id),
        (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1))) * Real.log D.natAbs ≤
        C * gaussClassNumber D)
    (h : gaussClassNumber D % 16 = 8) :
    Real.log D.natAbs ≤ 36 * C * gaussClassNumber D :=
  (oesterle_log_le_of_class_number_mod hD hC).2.2.2 h

/-- The case `v₂(h(D)) = 4` of the general form: the constant is `96 = 6 · 2⁴`. -/
example {D : ℤ}
    (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant D)
    {C : ℝ}
    (hC : (∏ p ∈ D.natAbs.primeFactors.erase (D.natAbs.primeFactors.sup id),
        (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1))) * Real.log D.natAbs ≤
        C * gaussClassNumber D)
    (h : gaussClassNumber D % 32 = 16) :
    Real.log D.natAbs ≤ 96 * C * gaussClassNumber D := by
  have := OesterleTwoAdic.log_le_of_mod_two_pow hD hC (k := 4) (by norm_num [h])
  rwa [show (OesterleTwoAdic.tableBound 4)⁻¹ = 96 by norm_num [OesterleTwoAdic.tableBound]]
    at this

/-- Fowler's square bound at `D = -15`. -/
example {C : ℝ}
    (hC : (∏ p ∈ (-15 : ℤ).natAbs.primeFactors.erase ((-15 : ℤ).natAbs.primeFactors.sup id),
        (1 - (⌊2 * Real.sqrt p⌋ : ℝ) / ((p : ℝ) + 1))) * Real.log (-15 : ℤ).natAbs ≤
        C * gaussClassNumber (-15)) :
    Real.log (-15 : ℤ).natAbs ≤ 6 * C * (gaussClassNumber (-15) : ℝ) ^ 2 :=
  oesterle_log_le_six_mul_sq GenusTwoRankTest.isFundamental_neg_fifteen hC

#check @OesterleTwoAdic.log_le_of_padicValNat_le
#check @OesterleTwoAdic.log_le_of_mod_two_pow
#check @oesterle_log_le_of_class_number_mod
#check @oesterle_log_le_six_mul_sq

end OesterleTheoremOneTwoAdicTest
