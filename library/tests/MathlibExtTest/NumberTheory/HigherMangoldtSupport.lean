/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HigherMangoldtSupport
import Mathlib.Tactic.NormNum.Prime

example : ArithmeticFunction.higherMangoldt 2 30 = 0 :=
  (ArithmeticFunction.higherMangoldt_support 2 30).2 (by
    rw [show 30 = 2 * (3 * 5) by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide), Nat.prime_two.primeFactors,
      Nat.prime_three.primeFactors, (by decide : Nat.Prime 5).primeFactors]; decide)
