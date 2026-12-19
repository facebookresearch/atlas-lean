/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EgyptianTwoTermDivisors

open MathlibExt.NumberTheory

-- For 2/3 the divisor 1 yields an ordered pair of distinct positive denominators.
example : ∃ z : ℕ × ℕ, (0 < z.1 ∧ z.1 < z.2 ∧ (2 : ℚ)/3 = 1/z.1 + 1/z.2) ∧
    2*z.1-3 = 1 :=
  (bijOn_two_unit_denominators 2 3 (by decide) (by decide) (by decide)).surjOn (by decide :
    (1 : ℕ) ∈ {d | 0 < d ∧ d < 3 ∧ d ∣ 3^2 ∧ 2 ∣ 3+d})

#print axioms bijOn_two_unit_denominators
