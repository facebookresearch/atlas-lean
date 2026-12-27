/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NineWinnersForPenalizedDivisorSumsThroughFiveThousandForty

import Mathlib

open Finset MetaMathlibExt

example :
    let s (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n
    (s 2520 : ℚ) ^ 22 / 2520 ^ 23 < (s 5040 : ℚ) ^ 22 / 5040 ^ 23 := by
  have h := nine_winners_for_penalized_divisor_sums_through_five_thousand_forty.1
  exact (h 22 (by decide) (by decide)).2.2 2520 (by decide) (by decide) (by decide)
