/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaver
import all CSLibExt.Computability.BusyBeaverOnesFive.Semantics
import all CSLibExt.Computability.BusyBeaverOnesFive.Lanes
import all CSLibExt.Computability.BusyBeaverOnesFive.Tape
import Mathlib.Tactic

/-!
# A binary counter that counts in steps of three

The right side is a binary counter with the digits `01` and `11`, lowest digit first. In every
round the head adds three to it. The machine never halts because the number of digits is odd, so
that the counter is full exactly at the end of a round.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver Program

/-- `1RB1LC_1LA1RB_1LD0LA_1RE0RD_---0RB` -/
def tally : Program := Ten.at ⟨some (true, true, 1), some (true, false, 2),
  some (true, false, 0), some (true, true, 1), some (true, false, 3), some (false, false, 0),
  some (true, true, 4), some (false, true, 3), none, some (false, true, 1)⟩

namespace tally

/-- The number `u` with `n` digits. -/
def digits : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, u => decide (u % 2 = 1) :: true :: digits n (u / 2)

theorem digits_zero (n : ℕ) : digits n 0 = rep n [false, true] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [digits, ih]; rfl

theorem digits_full (n : ℕ) : digits n (2 ^ n - 1) = rep n [true, true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := Nat.one_le_two_pow (n := n)
    have h1 : (2 ^ (n + 1) - 1) % 2 = 1 := by rw [pow_succ]; omega
    have h2 : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by rw [pow_succ]; omega
    rw [digits, h1, h2, ih]
    rfl

theorem increment (n u : ℕ) (hu : u + 1 < 2 ^ n) (l r : List Bool) :
    tally.Reach ⟨l, 1, digits n u ++ r⟩ (back l 0 (digits n (u + 1) ++ r)) := by
  induction n generalizing u l with
  | zero => exact absurd hu (by simp)
  | succ n ih =>
    rw [pow_succ] at hu
    rcases Nat.mod_two_eq_zero_or_one u with h | h
    · rw [digits, digits, h, show (u + 1) % 2 = 1 by omega, show (u + 1) / 2 = u / 2 by omega]
      exact .of 1 rfl
    · rw [digits, digits, h, show (u + 1) % 2 = 0 by omega,
        show (u + 1) / 2 = u / 2 + 1 by omega]
      exact (Reach.of 2 rfl).trans ((ih (u / 2) (by omega) _).trans (.of 2 rfl))

/-- The configurations at the start of each round. -/
def W (n u : ℕ) : Conf := ⟨[], 3, false :: true :: true :: true :: true :: (digits n u ++ [true])⟩

theorem round (n u : ℕ) (hu : u + 3 < 2 ^ n) : tally.Reach (W n u) (W n (u + 3)) :=
  (Reach.of 5 rfl).trans ((increment n u (by omega) _ _).trans ((Reach.of 9 rfl).trans
    ((increment n (u + 1) (by omega) _ _).trans ((Reach.of 1 rfl).trans
      ((increment n (u + 2) (by omega) _ _).trans (.of 6 rfl))))))

theorem overflow (n : ℕ) : tally.Reach₁ (W n (2 ^ n - 1)) (W (n + 2) 1) := by
  rw [W, digits_full, rep_pair]
  have h₁ : ∀ m l r, tally.Reach ⟨l, 1, rep m [true] ++ r⟩ ⟨rep m [true] ++ l, 1, r⟩ :=
    Reach.right fun _ _ => .of 1 rfl
  have h₂ : tally.Reach (back (rep (n + 2) [true, true] ++ [false, true]) 0 [true])
      (back [false, true] 0 (rep (n + 2) [false, true] ++ [true])) :=
    Reach.back (fun _ _ => .of 2 rfl) _ _ _
  have h₃ := increment (n + 2) 0 (Nat.one_lt_two_pow (by omega)) [true, true] [true]
  rw [digits_zero] at h₃
  rw [rep_pair] at h₂
  have e : true :: (rep (2 * n) [true] ++ [true, true, true, false, true]) =
      rep (2 * (n + 2)) [true] ++ [false, true] := by
    rw [show 2 * (n + 2) = 2 * n + 4 by omega]
    tape
  exact (Reach₁.of 4 rfl).trans ((h₁ (2 * n) _ _).trans ((Reach.of 2 (by rw [← e]; rfl)).trans
    (h₂.trans ((Reach.of 1 rfl).trans (h₃.trans (.of 6 rfl))))))

theorem full (k : ℕ) : tally.Reach (W (2 * k + 1) 1) (W (2 * k + 1) (2 ^ (2 * k + 1) - 1)) := by
  obtain ⟨j, hj⟩ : ∃ j, 2 ^ (2 * k + 1) = 3 * j + 2 := by
    induction k with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨j, hj⟩ := ih
      exact ⟨4 * j + 2, by rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, pow_add, hj]; omega⟩
  have h : ∀ i ≤ j, tally.Reach (W (2 * k + 1) 1) (W (2 * k + 1) (3 * i + 1)) := by
    intro i hi
    induction i with
    | zero => exact .refl _
    | succ i ih => exact (ih (by omega)).trans (round _ _ (by omega))
  rw [hj]
  exact h j le_rfl

theorem never_halts {M : Machine 5} (hM : tally.Fits M) : ¬ HaltsIn M 0 :=
  hM.not_halts_of_chain (fun k => W (2 * k + 1) 1) (.of 19 rfl) fun k =>
    (full k).trans₁ (overflow (2 * k + 1))

end tally

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
