/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport

/-! # The support bound and its contrapositive -/

namespace MetaMathlibExt

example (N : ℕ) (hodd : Odd N) (hperf : N.Perfect) (h3 : ¬3 ∣ N) :
    11 ≤ N.primeFactors.card :=
  oddPerfect_eleven_le_card_primeFactors_of_not_three_dvd N hodd hperf h3

example (N : ℕ) (hodd : Odd N) (hperf : N.Perfect) (hc : N.primeFactors.card ≤ 10) :
    3 ∣ N := by
  by_contra h
  have := oddPerfect_eleven_le_card_primeFactors_of_not_three_dvd N hodd hperf h
  omega

end MetaMathlibExt
