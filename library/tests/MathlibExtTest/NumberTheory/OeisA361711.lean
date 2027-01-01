/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA361711

open MathlibExt.NumberTheory.OeisA361711Wanted

example : Int.ModEq 125 (alternatingBinomialSquareSum 5) 1 := by
  exact alternating_binomial_square_prime_power_congruence_holds 5 1 (by decide)
    (by decide) (by decide)

example : Int.ModEq 15625 (alternatingBinomialSquareSum 25) 126 := by
  have h : alternatingBinomialSquareSum 5 = 126 := by decide
  rw [← h]
  exact alternating_binomial_square_prime_power_congruence_holds 5 2 (by decide)
    (by decide) (by decide)

example : Int.ModEq 343 (-2400) 1 := by
  have h : alternatingBinomialSquareSum 7 = -2400 := by decide
  rw [← h]
  exact alternating_binomial_square_prime_power_congruence_holds 7 1 (by decide)
    (by decide) (by decide)
