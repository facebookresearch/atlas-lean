/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.Nat.IteratedLog
set_option linter.privateModule false

-- An ordinary module import exposes computation of the definition.
private theorem iteratedLog_values :
    Nat.iteratedLog 2 0 = 0 ∧ Nat.iteratedLog 2 1 = 0 ∧ Nat.iteratedLog 2 2 = 1 ∧
      Nat.iteratedLog 2 3 = 1 ∧ Nat.iteratedLog 2 4 = 2 ∧ Nat.iteratedLog 2 16 = 3 := by
  decide +kernel

private theorem iteratedLog_large_boundary :
    Nat.iteratedLog 2 65535 = 3 ∧ Nat.iteratedLog 2 65536 = 4 ∧ Nat.iteratedLog 2 65537 = 4 := by
  decide +kernel

private theorem iteratedLog_other_bases :
    Nat.iteratedLog 3 8 = 1 ∧ Nat.iteratedLog 3 9 = 2 ∧
      Nat.iteratedLog 0 9 = 1 ∧ Nat.iteratedLog 1 9 = 1 := by
  decide +kernel

private theorem iteratedLog_base_api (b : ℕ) :
    Nat.iteratedLog b 0 = 0 ∧ Nat.iteratedLog b 1 = 0 ∧
      ∀ n : ℕ, n ≤ 1 → Nat.iteratedLog b n = 0 :=
  ⟨Nat.iteratedLog_zero_right b, Nat.iteratedLog_one_right b, fun _ hn => Nat.iteratedLog_of_right_le_one hn⟩

private theorem iteratedLog_step :
    Nat.iteratedLog 3 16 = Nat.iteratedLog 3 (Nat.log 3 16) + 1 :=
  Nat.iteratedLog_of_one_lt (by decide)

private theorem iteratedLog_monotonicity : Nat.iteratedLog 3 3 ≤ Nat.iteratedLog 3 16 :=
  Nat.iteratedLog_monotone (by decide : 3 ≤ 16)

private theorem iteratedLog_tower : 8 < (fun x : ℕ => 3 ^ x)^[Nat.iteratedLog 3 8] 2 :=
  Nat.lt_iterate_pow_iteratedLog (by decide) 8 2 (by decide)

-- Without the seed lower bound, the tower conclusion fails at seed and input one.
private theorem iteratedLog_tower_seed_needed :
    ¬ (1 < (fun x : ℕ => 2 ^ x)^[Nat.iteratedLog 2 1] 1) := by
  simp

-- At base one, no number of exponentiation steps from seed two reaches above two.
private theorem iteratedLog_tower_base_needed :
    ¬ (2 < (fun x : ℕ => 1 ^ x)^[Nat.iteratedLog 1 2] 2) := by
  decide +kernel

private theorem iteratedLog_base_pow :
    Nat.iteratedLog 3 (3 ^ 4) ≤ Nat.iteratedLog 3 4 + 1 ∧
      Nat.iteratedLog 0 (0 ^ 4) ≤ Nat.iteratedLog 0 4 + 1 ∧
      Nat.iteratedLog 1 (1 ^ 4) ≤ Nat.iteratedLog 1 4 + 1 :=
  ⟨Nat.iteratedLog_base_pow_le 4, Nat.iteratedLog_base_pow_le 4, Nat.iteratedLog_base_pow_le 4⟩

private theorem iteratedLog_product :
    Nat.iteratedLog 2 (3 * 4) ≤ max (Nat.iteratedLog 2 3) (Nat.iteratedLog 2 4) + 2 :=
  Nat.iteratedLog_two_mul_le 3 4

private theorem iteratedLog_power : Nat.iteratedLog 2 (4 ^ 3) ≤ Nat.iteratedLog 2 4 + 2 * 3 :=
  Nat.iteratedLog_two_pow_le 4 3

private theorem iteratedLog_polynomial :
    Nat.iteratedLog 2 16 ≤ Nat.iteratedLog 2 3 + Nat.iteratedLog 2 2 + 2 * 2 + 2 :=
  Nat.iteratedLog_two_le_of_le_mul_pow 2 2 3 16 (by decide)

-- Here `C = 0`, `k = 0`, and `n = 1`. Dropping the hypothesis would give this false bound.
private theorem iteratedLog_polynomial_bound_needed :
    ¬ (Nat.iteratedLog 2 16 ≤ Nat.iteratedLog 2 1 + Nat.iteratedLog 2 0 + 2 * 0 + 2) := by
  decide +kernel
