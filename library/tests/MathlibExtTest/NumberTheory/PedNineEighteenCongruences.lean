/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PedNineEighteenCongruences

open MetaMathlibExt PowerSeries

-- The first terms of all five progressions, including the endpoint n = 0.
example : 9 ∣ pedNineEighteen 16 ∧ 9 ∣ pedNineEighteen 25 ∧
    27 ∣ pedNineEighteen 142 ∧ 27 ∣ pedNineEighteen 223 ∧ 27 ∣ pedNineEighteen 547 := by
  simpa only [Nat.mul_zero, Nat.zero_add, Int.modEq_zero_iff_dvd] using
    pedNineEighteen_congruences_mod_nine_twentySeven 0

-- The last progression is a coefficient divisibility for the original generating series.
example (n : ℕ) : 27 ∣ coeff (729 * n + 547) pedNineEighteenSeries :=
  Int.modEq_zero_iff_dvd.mp (pedNineEighteen_congruences_mod_nine_twentySeven n).2.2.2.2
