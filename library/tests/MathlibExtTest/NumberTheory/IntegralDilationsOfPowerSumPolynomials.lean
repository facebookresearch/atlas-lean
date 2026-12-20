/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IntegralDilationsOfPowerSumPolynomials
meta import MathlibExt.NumberTheory.IntegralDilationsOfPowerSumPolynomials

#print axioms MetaMathlibExt.least_integral_dilations_of_the_first_twenty_power_sum_polynomials

section
open MetaMathlibExt.FriendlyPowerSums

#guard exponent 0 = 1 ∧ exponent 19 = 20
#guard denominator 0 = 2 ∧ denominator 11 = 2730 ∧ denominator 19 = 6930
#guard dilation 11 = 2730 ∧ dilation 19 = 2310
end

-- The theorem at $k = 1$, where `denominator 0 = 2`.
example (m : ℕ) :
    Polynomial.C (m : ℚ) * MetaMathlibExt.FriendlyPowerSums.F 0 ∈
      Polynomial.liftsRing (Int.castRingHom ℚ) ↔
      MetaMathlibExt.FriendlyPowerSums.denominator 0 ∣ m :=
  MetaMathlibExt.least_integral_dilations_of_the_first_twenty_power_sum_polynomials.2.1 0 m
