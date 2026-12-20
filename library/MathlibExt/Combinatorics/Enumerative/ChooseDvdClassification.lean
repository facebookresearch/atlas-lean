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
  have choose_three_le {n k : ℕ} (h3 : 3 ≤ k) (hk : k ≤ n / 2) :
      Nat.choose n 3 ≤ Nat.choose n k := by
    induction k, h3 using Nat.le_induction with
    | base => rfl
    | succ k h3 ih =>
        exact ih (by omega) |>.trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have choose_three_formula (n : ℕ) :
      6 * Nat.choose n 3 = n * (n - 1) * (n - 2) := by
    have h2 := Nat.choose_succ_right_eq n 1
    have h3 := Nat.choose_succ_right_eq n 2
    simp only [Nat.choose_one_right] at h2
    norm_num at h2 h3 ⊢
    nlinarith
  have choose_three_gt (m s : ℕ) (hs : 4 ≤ s) (hsm : 2 * s ≤ m) :
      s * (m + 1 - s) < Nat.choose (m - 1) 3 := by
    have hm : 8 ≤ m := by omega
    have hright : m + 1 - s ≤ m - 3 := by omega
    have hprod : 2 * (s * (m + 1 - s)) ≤ m * (m - 3) := by
      calc
        2 * (s * (m + 1 - s)) = (2 * s) * (m + 1 - s) := by ring
        _ ≤ m * (m - 3) := Nat.mul_le_mul hsm hright
    have hbase : 3 * m < (m - 1) * (m - 2) := by
      have hm1 : m - 1 + 1 = m := by omega
      have hm2 : m - 2 + 2 = m := by omega
      nlinarith
    have hm3 : 0 < m - 3 := by omega
    have hstrict : 3 * m * (m - 3) < (m - 1) * (m - 2) * (m - 3) :=
      Nat.mul_lt_mul_of_pos_right hbase hm3
    have hformula := choose_three_formula (m - 1)
    have hsub1 : m - 1 - 1 = m - 2 := by omega
    have hsub2 : m - 1 - 2 = m - 3 := by omega
    rw [hsub1, hsub2] at hformula
    have hstrict' : 6 * (s * (m + 1 - s)) <
        (m - 1) * (m - 2) * (m - 3) := by
      calc
        6 * (s * (m + 1 - s)) = 3 * (2 * (s * (m + 1 - s))) := by ring
        _ ≤ 3 * (m * (m - 3)) := Nat.mul_le_mul_left 3 hprod
        _ = 3 * m * (m - 3) := by ring
        _ < (m - 1) * (m - 2) * (m - 3) := hstrict
    omega
  constructor
  · intro hdvd
    have hle : Nat.choose (m - 1) (s - 1) ≤ s * (m + 1 - s) := by
      apply Nat.le_of_dvd
      · exact Nat.mul_pos (by omega) (by omega)
      · exact hdvd
    by_cases hs2 : s = 2
    · exact Or.inr hs2
    by_cases hs3 : s = 3
    · left
      constructor
      · subst s
        have hmlo : 6 ≤ m := by omega
        have hmhi : m ≤ 7 := by
          by_contra hnot
          have hm8 : 8 ≤ m := by omega
          have hright : 3 * (m + 1 - 3) < Nat.choose (m - 1) 2 := by
            rw [Nat.choose_two_right]
            have hsub : m - 1 - 1 = m - 2 := by omega
            rw [hsub]
            have heven : Even ((m - 1) * (m - 2)) := by
              rcases Nat.even_or_odd m with hm | hm
              · have hm2 : Even (m - 2) := by
                  rcases hm with ⟨k, hk⟩
                  use k - 1
                  omega
                exact hm2.mul_left (m - 1)
              · have hm1 : Even (m - 1) := by
                  rcases hm with ⟨k, hk⟩
                  use k
                  omega
                exact hm1.mul_right (m - 2)
            rw [Nat.lt_div_iff_mul_lt' heven.two_dvd]
            have hmul : 6 * (m - 2) < (m - 1) * (m - 2) :=
              Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
            have heq : 2 * (3 * (m + 1 - 3)) = 6 * (m - 2) := by omega
            rw [heq]
            exact hmul
          have heq : Nat.choose (m - 1) (3 - 1) = Nat.choose (m - 1) 2 := by
            norm_num
          rw [heq] at hle
          omega
        interval_cases m
        · norm_num [Nat.choose] at hdvd
        · rfl
      · exact hs3
    · have hs4 : 4 ≤ s := by omega
      have hhalf : s - 1 ≤ (m - 1) / 2 := by omega
      have hlower : Nat.choose (m - 1) 3 ≤ Nat.choose (m - 1) (s - 1) :=
        choose_three_le (by omega) hhalf
      have hgt : s * (m + 1 - s) < Nat.choose (m - 1) 3 :=
        choose_three_gt m s hs4 (by omega)
      omega
  · intro h
    rcases h with ⟨rfl, rfl⟩ | rfl
    · norm_num [Nat.choose]
    · simp

end Nat
