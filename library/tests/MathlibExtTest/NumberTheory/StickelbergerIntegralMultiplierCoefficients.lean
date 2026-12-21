/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.StickelbergerIntegralMultiplierCoefficients

open MonoidAlgebra MetaMathlibExt

example :
    let G := (ZMod 5)ˣ
    let θ : MonoidAlgebra ℚ G := ofCoeff (Finsupp.equivFunOnFinite.symm
      (fun g : G ↦ (((g⁻¹ : G) : ZMod 5).val : ℚ) / 5))
    let b := ZMod.unitOfIsCoprime 2 (Int.isCoprime_iff_gcd_eq_one.mpr (by decide) :
      IsCoprime (2 : ℤ) ((5 : ℕ) : ℤ))
    ((single 1 (2 : ℚ) - single b 1) * θ).coeff (1 : G) = 0 := by
  have h := stickelberger_integral_multiplier_coefficients 5 2
    (Int.isCoprime_iff_gcd_eq_one.mpr (by decide)) (1 : (ZMod 5)ˣ)
  rw [show (((1 : (ZMod 5)ˣ) : ZMod 5).val : ℚ) = 1 from rfl] at h
  rw [inv_one] at h
  exact h.trans (by decide +kernel)

/-- A negative multiplier: for `b = -1` the coefficient at `1` is `⌊-1/5⌋ = -1`. -/
example :
    let G := (ZMod 5)ˣ
    let θ : MonoidAlgebra ℚ G := ofCoeff (Finsupp.equivFunOnFinite.symm
      (fun g : G ↦ (((g⁻¹ : G) : ZMod 5).val : ℚ) / 5))
    let b := ZMod.unitOfIsCoprime (-1) (Int.isCoprime_iff_gcd_eq_one.mpr (by decide) :
      IsCoprime (-1 : ℤ) ((5 : ℕ) : ℤ))
    ((single 1 ((-1 : ℤ) : ℚ) - single b 1) * θ).coeff (1 : G) = -1 := by
  have h := stickelberger_integral_multiplier_coefficients 5 (-1)
    (Int.isCoprime_iff_gcd_eq_one.mpr (by decide)) (1 : (ZMod 5)ˣ)
  rw [show (((1 : (ZMod 5)ˣ) : ZMod 5).val : ℚ) = 1 from rfl] at h
  rw [inv_one] at h
  exact h.trans (by norm_num [Int.floor_eq_iff])
