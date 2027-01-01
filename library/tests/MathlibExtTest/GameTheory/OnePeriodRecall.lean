/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.OnePeriodRecall
import Mathlib.Tactic.NormNum

/-!
# Tests for uncoupled rules with one period of memory

* In the game where both players are paid for matching, two rules that copy the other player's
  last action never reach a pure equilibrium from (false, true).
* Alternating strict better reply in the game where both players are paid for matching, and in
  matching pennies.
-/

open MathlibExt.GameTheory.OnePeriodRecall

-- The rule of player `1` that copies the last action of player `2`.
private def copyFirst : Rule := fun _ a => a.2

-- The rule of player `2` that copies the last action of player `1`.
private def copySecond : Rule := fun _ a => a.1

-- Two copiers exchange their actions at every step.
private theorem play_copy (t : ℕ) :
    play copyFirst copySecond matching matching (false, true) t =
      if t % 2 = 0 then (false, true) else (true, false) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [play, ih]
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · have h' : (t + 1) % 2 = 1 := by omega
      simp [h, h', copyFirst, copySecond]
    · have h' : (t + 1) % 2 = 0 := by omega
      simp [h, h', copyFirst, copySecond]

/-- **Two copiers in the game where both players are paid for matching never reach a pure Nash
equilibrium from the start (false, true).** -/
theorem copiers_not_reachesNash :
    ¬ ReachesNash copyFirst copySecond matching matching (false, true) := by
  rintro ⟨T, b, -, hc⟩
  have h1 := hc T le_rfl
  have h2 := hc (T + 1) (by omega)
  rw [play_copy] at h1 h2
  rcases Nat.mod_two_eq_zero_or_one T with h | h
  · have h' : (T + 1) % 2 = 1 := by omega
    rw [ite_eq_left h] at h1
    rw [ite_eq_right (by omega)] at h2
    rw [← h1] at h2
    simp at h2
  · have h' : (T + 1) % 2 = 0 := by omega
    rw [ite_eq_right (by omega)] at h1
    rw [ite_eq_left h'] at h2
    rw [← h1] at h2
    simp at h2

/-- **In the game where both players are paid for matching, alternating strict better reply from
(false, true) is at (true, true) at time $1$ and at time $4$.** -/
theorem altPlay_matching :
    altPlay matching matching (false, true) 1 = (true, true) ∧
    altPlay matching matching (false, true) 4 = (true, true) := by
  norm_num [altPlay, altStep, matching, MathlibExt.GameTheory.IdentityCoordination.payoff]

/-- **In matching pennies, which has no pure Nash equilibrium, alternating strict better reply from
(true, false) switches at each of the first $4$ turns and comes back to its start.** -/
theorem altPlay_pennies :
    altPlay matching (fun a => 1 - matching a) (true, false) 1 = (false, false) ∧
    altPlay matching (fun a => 1 - matching a) (true, false) 2 = (false, true) ∧
    altPlay matching (fun a => 1 - matching a) (true, false) 3 = (true, true) ∧
    altPlay matching (fun a => 1 - matching a) (true, false) 4 = (true, false) := by
  norm_num [altPlay, altStep, matching, MathlibExt.GameTheory.IdentityCoordination.payoff]
