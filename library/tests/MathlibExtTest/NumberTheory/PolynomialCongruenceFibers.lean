/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PolynomialCongruenceFibers

open Polynomial

example : Nat.card {x : ZMod 15 // (X^2 : ℤ[X]).aeval x = 1} =
    Nat.card {x : ZMod 3 // (X^2 : ℤ[X]).aeval x = 1} *
    Nat.card {x : ZMod 5 // (X^2 : ℤ[X]).aeval x = 1} :=
  card_congruence_fiber_mul (X^2) 1 (by decide : Nat.Coprime 3 5)

#print axioms Polynomial.card_congruence_fiber_prime_powers
