/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticGaussSumSign
import Mathlib.Tactic.NormNum.Prime

namespace MetaMathlibExt

-- A composite modulus `p = 9 ≡ 1 (mod 4)`.
example : ∑ n ∈ Finset.range 9, Complex.exp (2 * Real.pi * Complex.I * n ^ 2 / 9) =
    (Real.sqrt 9 : ℂ) :=
  sum_range_cexp_sq_of_mod_four_eq_one (by norm_num)

-- The smallest odd prime, `p = 3 ≡ 3 (mod 4)`.
example : ∑ n ∈ Finset.range 3, Complex.exp (2 * Real.pi * Complex.I * n ^ 2 / 3) =
    Complex.I * (Real.sqrt 3 : ℂ) :=
  sum_range_cexp_sq_of_mod_four_eq_three (by norm_num)

-- The Gauss sum of the quadratic character modulo `5` and modulo `7`.
example : haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    gaussSum ((quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar =
      (Real.sqrt 5 : ℂ) :=
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  gaussSum_quadraticChar_stdAddChar_of_mod_four_eq_one (by norm_num)

example : haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    gaussSum ((quadraticChar (ZMod 7)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar =
      Complex.I * (Real.sqrt 7 : ℂ) :=
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  gaussSum_quadraticChar_stdAddChar_of_mod_four_eq_three (by norm_num)

-- The sum over squares agrees with the Gauss sum for `p = 11`.
example : haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    ∑ n ∈ Finset.range 11, Complex.exp (2 * Real.pi * Complex.I * n ^ 2 / 11) =
      gaussSum ((quadraticChar (ZMod 11)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar :=
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  sum_range_cexp_sq_eq_gaussSum (by norm_num)

end MetaMathlibExt
