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
  ncard_values_crt (X ^ 2 : ℤ[X]) (m := 3) (n := 5) (by decide) (by decide) (by decide)

#print axioms Polynomial.ncard_values_prime_powers
