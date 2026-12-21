/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.GcdHarmonicMean
import Mathlib.Tactic.NormNum

example : (4 : ℚ) / (∑ a ∈ Finset.range 4, ((Nat.gcd 4 a : ℚ)⁻¹)) = 16/11 := by
  apply (Nat.harmonicMean_gcd (by decide : 0 < 4)).trans
  norm_num [show Nat.divisors 4 = {1, 2, 4} by decide, Nat.totient_prime_pow Nat.prime_two,
    show Nat.totient 4 = 2 by decide, show Nat.totient 2 = 1 by decide]
