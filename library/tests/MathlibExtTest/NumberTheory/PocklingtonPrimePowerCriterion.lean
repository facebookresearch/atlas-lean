/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PocklingtonPrimePowerCriterion
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.Prime

-- The witness `a = 2` certifies `13 = 3 * 2 ^ 2 + 1`.
example : Nat.Prime 13 := by
  apply MetaMathlibExt.pocklington_prime_power_criterion 13 3 2 2
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · refine ⟨2, ?_, ?_⟩
    · norm_num
    · norm_num

-- The witness `a = 5` certifies `97 = 3 * 2 ^ 5 + 1`.
example : Nat.Prime 97 := by
  apply MetaMathlibExt.pocklington_prime_power_criterion 97 3 2 5
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · refine ⟨5, ?_, ?_⟩
    · norm_num
    · norm_num

-- Known part 6 has two different prime divisors; the cofactor 2 need not be coprime.
example : Nat.Prime 13 := by
  apply MetaMathlibExt.pocklington_factored_part (F := 6) (R := 2) rfl (by decide) (by decide)
  intro p hp
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
  rw [show 6 = 2 * 3 by decide] at hd
  rcases hp.dvd_mul.mp hd with h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
    exact ⟨2, by decide, by decide⟩
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
    exact ⟨3, by decide, by decide⟩
