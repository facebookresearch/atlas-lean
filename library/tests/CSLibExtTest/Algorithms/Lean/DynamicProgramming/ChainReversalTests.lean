/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.DynamicProgramming.ChainReversal

/-!
# Tests for the optimal reversal of a chain

Each example applies `chainReversal_cost` to an arbitrary solution of the recursion.

* With `m = 3` slots and `t = 10` steps the bracket is `r = 3` (`binom(4, 3) = 4 < 10 ≤ 10 =
  binom(5, 3)`, the end of the bracket), so the least cost is `3 · 10 - binom(5, 4) = 25`.
* With `t = 11` steps, just after the end of that bracket, `r = 4` (`10 < 11 ≤ 20 = binom(6, 3)`)
  and the least cost is `4 · 11 - binom(6, 4) = 29`.
* With one slot, `r = t` and the closed form gives back `C(t, 1) = t (t + 1) / 2`.
* With one step, `r = 1` and the closed form gives back `C(1, m) = 1`.
* With at least `t - 1` slots, `2 ≤ t ≤ m + 1`, the bracket is `r = 2` and the cost is `2 t - 1`:
  the `t` steps of the chain and `t - 1` further forward steps.
-/

open Cslib.Algorithms.Lean.ChainReversal

namespace CSLibExtTest.Algorithms.Lean.DynamicProgramming.ChainReversal

variable {C : ℕ → ℕ → ℕ}

/-- Ten steps with three slots cost `25` forward steps (the end of the bracket `r = 3`). -/
example (h1 : ∀ m, 1 ≤ m → C 1 m = 1) (hm1 : ∀ t, 1 ≤ t → 2 * C t 1 = t * (t + 1))
    (hrec : ∀ t m, 2 ≤ t → 2 ≤ m →
      (∀ y, 1 ≤ y → y < t → C t m ≤ y + C (t - y) (m - 1) + C y m) ∧
      ∃ y, 1 ≤ y ∧ y < t ∧ C t m = y + C (t - y) (m - 1) + C y m) :
    C 10 3 = 25 := by
  have h := (chainReversal_cost h1 hm1 hrec).2.1 10 3 3 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  have e : (3 + 3 - 1).choose (3 + 1) = 5 := by decide
  omega

/-- Eleven steps with three slots cost `29` forward steps (the start of the bracket `r = 4`). -/
example (h1 : ∀ m, 1 ≤ m → C 1 m = 1) (hm1 : ∀ t, 1 ≤ t → 2 * C t 1 = t * (t + 1))
    (hrec : ∀ t m, 2 ≤ t → 2 ≤ m →
      (∀ y, 1 ≤ y → y < t → C t m ≤ y + C (t - y) (m - 1) + C y m) ∧
      ∃ y, 1 ≤ y ∧ y < t ∧ C t m = y + C (t - y) (m - 1) + C y m) :
    C 11 3 = 29 := by
  have h := (chainReversal_cost h1 hm1 hrec).2.1 11 3 4 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  have e : (3 + 4 - 1).choose (3 + 1) = 15 := by decide
  omega

/-- With one slot the closed form, with `r = t`, gives `C(t, 1) = t (t + 1) / 2`. -/
example (h1 : ∀ m, 1 ≤ m → C 1 m = 1) (hm1 : ∀ t, 1 ≤ t → 2 * C t 1 = t * (t + 1))
    (hrec : ∀ t m, 2 ≤ t → 2 ≤ m →
      (∀ y, 1 ≤ y → y < t → C t m ≤ y + C (t - y) (m - 1) + C y m) ∧
      ∃ y, 1 ≤ y ∧ y < t ∧ C t m = y + C (t - y) (m - 1) + C y m)
    (t : ℕ) (ht : 1 ≤ t) : C t 1 = t * (t + 1) / 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  have h := (chainReversal_cost h1 hm1 hrec).2.1 (n + 1) 1 (n + 1) ht le_rfl (by omega)
    (by rw [show 1 + (n + 1) - 2 = n by omega, Nat.choose_one_right]; omega)
    (by rw [show 1 + (n + 1) - 1 = n + 1 by omega, Nat.choose_one_right])
  rw [show 1 + (n + 1) - 1 = n + 1 by omega, show 1 + 1 = 2 by rfl,
    Nat.choose_two_right] at h
  have hd : 2 ∣ (n + 1) * (n + 1 - 1) := by
    rw [show n + 1 - 1 = n by omega, mul_comm]; exact (Nat.even_mul_succ_self n).two_dvd
  have hd' : 2 ∣ (n + 1) * (n + 1 + 1) := (Nat.even_mul_succ_self (n + 1)).two_dvd
  obtain ⟨c, hc⟩ := hd
  obtain ⟨a, ha⟩ := hd'
  rw [hc, Nat.mul_div_cancel_left _ two_pos] at h
  rw [ha, Nat.mul_div_cancel_left _ two_pos]
  have : 2 * a + 2 * c = 2 * ((n + 1) * (n + 1)) := by
    rw [← ha, ← hc, show n + 1 - 1 = n by omega]; ring
  omega

/-- With one step the closed form, with `r = 1`, gives `C(1, m) = 1`. -/
example (h1 : ∀ m, 1 ≤ m → C 1 m = 1) (hm1 : ∀ t, 1 ≤ t → 2 * C t 1 = t * (t + 1))
    (hrec : ∀ t m, 2 ≤ t → 2 ≤ m →
      (∀ y, 1 ≤ y → y < t → C t m ≤ y + C (t - y) (m - 1) + C y m) ∧
      ∃ y, 1 ≤ y ∧ y < t ∧ C t m = y + C (t - y) (m - 1) + C y m)
    (m : ℕ) (hm : 1 ≤ m) : C 1 m = 1 := by
  have h := (chainReversal_cost h1 hm1 hrec).2.1 1 m 1 le_rfl hm le_rfl
    (by rw [Nat.choose_eq_zero_of_lt (by omega)]; omega)
    (by rw [show m + 1 - 1 = m by omega, Nat.choose_self])
  rwa [show m + 1 - 1 = m by omega, Nat.choose_eq_zero_of_lt (by omega), add_zero,
    one_mul] at h

/-- With plenty of memory, `t - 1` further forward steps are enough: `C(t, m) = 2 t - 1` for
`2 ≤ t ≤ m + 1`. -/
example (h1 : ∀ m, 1 ≤ m → C 1 m = 1) (hm1 : ∀ t, 1 ≤ t → 2 * C t 1 = t * (t + 1))
    (hrec : ∀ t m, 2 ≤ t → 2 ≤ m →
      (∀ y, 1 ≤ y → y < t → C t m ≤ y + C (t - y) (m - 1) + C y m) ∧
      ∃ y, 1 ≤ y ∧ y < t ∧ C t m = y + C (t - y) (m - 1) + C y m)
    (t m : ℕ) (ht : 2 ≤ t) (htm : t ≤ m + 1) : C t m + 1 = 2 * t := by
  have hm : 1 ≤ m := by omega
  have h := (chainReversal_cost h1 hm1 hrec).2.1 t m 2 (by omega) hm (by norm_num)
    (by rw [show m + 2 - 2 = m by omega, Nat.choose_self]; omega)
    (by rw [show m + 2 - 1 = m + 1 by omega, Nat.choose_succ_self_right]; exact htm)
  rwa [show m + 2 - 1 = m + 1 by omega, Nat.choose_self] at h

end CSLibExtTest.Algorithms.Lean.DynamicProgramming.ChainReversal
