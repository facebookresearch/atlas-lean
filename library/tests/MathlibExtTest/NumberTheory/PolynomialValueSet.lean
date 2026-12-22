/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PolynomialValueSet

open Polynomial

-- Specialize to the square polynomial and the coprime factors of 15.
example : (Set.range (fun x : ZMod 15 => (X ^ 2 : ℤ[X]).aeval x)).ncard =
    (Set.range (fun x : ZMod 3 => (X ^ 2 : ℤ[X]).aeval x)).ncard *
      (Set.range (fun x : ZMod 5 => (X ^ 2 : ℤ[X]).aeval x)).ncard :=
  ncard_values_crt (X ^ 2 : ℤ[X]) (m := 3) (n := 5)
    (_hm := by decide) (_hn := by decide) (h := by decide)

-- The companion accepts modulus zero, and an image in `ZMod 0` need not have count zero.
example : (Set.range (fun x : ZMod 0 => (C 7 : ℤ[X]).aeval x)).ncard = 1 := by
  have h := ncard_values_crt_of_coprime (C 7 : ℤ[X]) (m := 0) (n := 1) (h := by decide)
  rw [Nat.zero_mul] at h
  rw [h]
  simp only [aeval_C, Set.range_const, Set.ncard_singleton, mul_one]

#print axioms Polynomial.ncard_values_crt_of_coprime
#print axioms Polynomial.ncard_values_crt
#print axioms Polynomial.ncard_values_prime_powers
