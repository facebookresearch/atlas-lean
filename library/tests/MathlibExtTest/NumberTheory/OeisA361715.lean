/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA361715

/-! # Tests for the truncated Apéry supercongruence -/

namespace MathlibExtTest.NumberTheory.OeisA361715

open MathlibExt.NumberTheory.OeisA361715Wanted

example : Int.ModEq (5 ^ 9) (truncatedAperySum 25) (truncatedAperySum 5) :=
  truncated_apery_prime_power_congruence_holds 5 2 (by decide) (by decide) (by decide)

example : Int.ModEq (7 ^ 9) (truncatedAperySum 49) (truncatedAperySum 7) :=
  truncated_apery_prime_power_congruence_holds 7 2 (by decide) (by decide) (by decide)

example : Int.ModEq (5 ^ 12) (truncatedAperySum 125) (truncatedAperySum 25) :=
  truncated_apery_prime_power_congruence_holds 5 3 (by decide) (by decide) (by decide)

example : Int.ModEq (7 ^ 15) (truncatedAperySum 2401) (truncatedAperySum 343) :=
  truncated_apery_prime_power_congruence_holds 7 4 (by decide) (by decide) (by decide)

-- Descend twice and evaluate the five-term sum to get a residue for the 125-term sum.
example : Int.ModEq (5 ^ 9) (truncatedAperySum 125) 6876 := by
  have h₃ := truncated_apery_prime_power_congruence_holds 5 3 (by decide) (by decide) (by decide)
  have h₂ := truncated_apery_prime_power_congruence_holds 5 2 (by decide) (by decide) (by decide)
  have h : Int.ModEq (5 ^ 9) (truncatedAperySum 125) (truncatedAperySum 5) :=
    (h₃.of_dvd (pow_dvd_pow (5 : ℤ) (by decide : 9 ≤ 12))).trans h₂
  have h₅ : truncatedAperySum 5 = 6876 := by
    simp [truncatedAperySum, Finset.sum_range_succ, Nat.multichoose_eq, Nat.choose_succ_succ]
  simpa only [h₅, Nat.cast_ofNat] using h

end MathlibExtTest.NumberTheory.OeisA361715
