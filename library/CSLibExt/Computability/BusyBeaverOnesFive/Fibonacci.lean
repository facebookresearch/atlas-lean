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
# A machine with two counters in Fibonacci representation

The machine turns `(10)ⁿ 1ⁿ⁺¹` into `(10)ⁿ⁺¹ 1ⁿ⁺²`, and on the way it does the same for all smaller
numbers on a part of the tape.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver Program

/-- `1RB0RA_0LC1RA_1RE1LD_1LC0LD_---0RB` -/
def fibonacci : Program := Ten.at ⟨some (true, true, 1), some (false, true, 0),
  some (false, false, 2), some (true, true, 0), some (true, true, 4), some (true, false, 3),
  some (true, false, 2), some (false, false, 3), none, some (false, true, 1)⟩

namespace fibonacci

/-- `n` blocks `10` and `n + 1` cells `1` behind the head. -/
def S (n : ℕ) (P R : List Bool) : Conf :=
  ⟨rep (n + 1) [true] ++ (rep n [false, true] ++ P), 1, R⟩

theorem grow (n : ℕ) (P R : List Bool) :
    fibonacci.Reach₁ (S n (false :: false :: P) (false :: R)) (S (n + 1) P R) := by
  induction n using Nat.strong_induction_on generalizing P R with
  | _ n ih =>
    cases n with
    | zero => exact .of 6 rfl
    | succ m =>
      have h₁ : fibonacci.Reach
          (back (rep (m + 1) [true] ++ (rep (m + 1) [false, true] ++ false :: false :: P)) 3
            (true :: false :: R))
          (back (rep (m + 1) [false, true] ++ false :: false :: P) 3
            (rep (m + 1) [false] ++ true :: false :: R)) :=
        Reach.back (fun _ _ => .of 1 rfl) _ _ _
      have h₂ : fibonacci.Reach
          (back (rep (m + 1) [false, true] ++ false :: false :: P) 3
            (rep (m + 1) [false] ++ true :: false :: R))
          (back (false :: false :: P) 3
            (rep (m + 1) [true, true] ++ (rep (m + 1) [false] ++ true :: false :: R))) :=
        Reach.back (fun _ _ => .of 2 rfl) _ _ _
      have h₃ : fibonacci.Reach
          ⟨true :: false :: true :: P, 0,
            rep (2 * m + 1) [true] ++ (rep (m + 1) [false] ++ true :: false :: R)⟩
          ⟨rep (2 * m + 1) [false] ++ true :: false :: true :: P, 0,
            rep (m + 1) [false] ++ true :: false :: R⟩ :=
        Reach.right (fun _ _ => .of 1 rfl) _ _ _
      have h₄ : ∀ k ≤ m, fibonacci.Reach
          (S 0 (rep (2 * m + 1) [false] ++ true :: false :: true :: P)
            (rep m [false] ++ true :: false :: R))
          (S k (rep (2 * (m - k) + 1) [false] ++ true :: false :: true :: P)
            (rep (m - k) [false] ++ true :: false :: R)) := by
        intro k
        induction k with
        | zero => exact fun _ => .refl _
        | succ k ihk =>
          intro hk
          have := ih k (by omega)
            (rep (2 * (m - (k + 1)) + 1) [false] ++ true :: false :: true :: P)
            (rep (m - (k + 1)) [false] ++ true :: false :: R)
          have e₁ : m - k = m - (k + 1) + 1 := by omega
          have h := ihk (by omega)
          rw [e₁] at h
          exact h.trans this.reach
      have h₄ := h₄ m le_rfl
      rw [Nat.sub_self] at h₄
      rw [rep_pair] at h₂
      refine (Reach₁.of 1 rfl).trans (h₁.trans (h₂.trans ((Reach.of 4 rfl).trans (h₃.trans
        ((Reach.of 1 rfl).trans (h₄.trans ((Reach.of 2 rfl).trans ?_)))))))
      rw [Nat.mul_zero, S]
      tape
      rw [rep_cons₂, rep_cons₂]
      exact .refl _

theorem never_halts {M : Machine 5} (hM : fibonacci.Fits M) : ¬ HaltsIn M 0 := by
  refine hM.not_halts_of_chain (fun n => S n [] []) (.of 1 rfl) fun n => ?_
  have h₁ : fibonacci.Reach (S n [] []) (S n [false, false] [false]) := fun _ _ _ hC =>
    ⟨0, hC.state, fun i => (hC.left i).trans (by
      simp only [S, List.append_nil, ← List.append_assoc]
      rw [show [false, false] = [false] ++ [false] from rfl, ← List.append_assoc,
        getD_append_blank, getD_append_blank]), fun i => (hC.right i).trans (by cases i <;> rfl)⟩
  exact h₁.trans₁ (grow n [] [])

end fibonacci

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
