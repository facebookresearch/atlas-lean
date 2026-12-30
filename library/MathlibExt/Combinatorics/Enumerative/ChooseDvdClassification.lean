/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# When `C(m-1, s-1)` divides `s (m + 1 - s)`

For `2 ≤ s` and `2 s < m + 1`, the binomial coefficient `C(m-1, s-1)` divides `s (m + 1 - s)` exactly when
`s = 2` or `(m, s) = (7, 3)`.

## Main declarations

* `Nat.choose_sub_one_dvd_mul_iff`
-/

@[expose] public section

namespace Nat

/-- For `2 ≤ s` and `2 s < m + 1`, `C(m - 1, s - 1) ∣ s * (m + 1 - s)` iff `(m, s) = (7, 3)` or `s = 2`. -/
theorem choose_sub_one_dvd_mul_iff (m s : ℕ)
    (hs : 2 ≤ s) (hsmall : 2 * s < m + 1) :
    Nat.choose (m - 1) (s - 1) ∣ s * (m + 1 - s) ↔
      (m = 7 ∧ s = 3) ∨ s = 2 := by
  -- Lower the index by one so that the factor `m + 1 - s` cancels.
  have hstep := choose_succ_right_eq (m - 1) (s - 2)
  rw [show s - 2 + 1 = s - 1 by omega, show m - 1 - (s - 2) = m + 1 - s by omega] at hstep
  rw [← Nat.mul_dvd_mul_iff_right (show 0 < s - 1 by omega), hstep, Nat.mul_right_comm s,
    Nat.mul_dvd_mul_iff_right (show 0 < m + 1 - s by omega)]
  constructor
  · intro hdvd
    by_cases hs2 : s = 2
    · exact Or.inr hs2
    by_cases hs3 : s = 3
    · subst s
      change (m - 1).choose 1 ∣ 6 at hdvd
      rw [choose_one_right] at hdvd
      have := Nat.eq_of_dvd_of_lt_two_mul (by decide) hdvd (by omega)
      omega
    -- For `s ≥ 4`, even the coefficient at index two exceeds `s * (s - 1)`.
    have hlower (k : ℕ) (hk : k ≤ s - 2) : (m - 1).choose k ≤ (m - 1).choose (s - 2) := by
      induction hk using Nat.decreasingInduction with
      | self => rfl
      | of_succ k hk ih => exact (choose_le_succ_of_lt_half_left (by omega)).trans ih
    have hgt : s * (s - 1) < (m - 1).choose 2 := by
      apply Nat.lt_of_mul_lt_mul_right (a := 2)
      rw [choose_succ_right_eq (m - 1) 1, choose_one_right, Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
    have hle := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hdvd
    exact (hgt.not_ge ((hlower 2 (by omega)).trans hle)).elim
  · rintro (⟨rfl, rfl⟩ | rfl)
    · decide
    · simp

end Nat
