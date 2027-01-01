/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.WaitDie

/-! # Wait-die with two transactions and a shared item -/

namespace Cslib.Databases.WaitDieTests

open LockState

-- Transaction 1 is older. Both transactions also hold shared locks on item 9.
private def history : List (Action 2 ℕ) :=
  [.lock 1 5 .exclusive, .lock 0 7 .exclusive, .lock 0 9 .shared, .lock 1 9 .shared]

private def state : LockState (Fin 2) ℕ ℕ :=
  ofSchedule history 4 (by decide)
    ⟨fun t => 10 - t.val, by intro a b he; dsimp only at he; omega⟩ (fun t => 3 + 4 * t.val)

private theorem holds_five : state.holds 1 5 .exclusive := by
  rw [state, holds_ofSchedule_iff]
  decide

private theorem holds_seven : state.holds 0 7 .exclusive := by
  rw [state, holds_ofSchedule_iff]
  decide

example : state.holds 1 5 Access.read.mode ∧ state.holds 1 5 Access.write.mode ∧
    ¬ state.holds 0 5 .shared := by
  obtain ⟨access, exclude⟩ := state.exclusive_access holds_five
  exact ⟨access .read, access .write, exclude 0 (by decide) .shared⟩

example : state.waitDie 1 0 7 (by decide) holds_seven = .pending state :=
  waitDie_of_older _ holds_seven (by decide)

example : state.holds 0 9 .shared ∧
    ∃ s, state.waitDie 0 1 5 (by decide) holds_five = .restarted 0 s ∧
      s.timestamp 0 = 10 ∧ s.attempt 0 = 4 ∧ s.attempt 1 = 7 ∧
      ¬ s.holds 0 7 .exclusive ∧ ¬ s.holds 0 9 .shared ∧
      s.holds 1 9 .shared ∧ s.holds 1 5 .exclusive ∧ ¬ s.holds 0 5 .exclusive := by
  obtain ⟨_, s, he, stamp, inc, keep, locks⟩ :=
    waitDie_of_not_older (r := 0) (by decide) holds_five (by decide)
  refine ⟨?_, s, he, ?_⟩
  · rw [state, holds_ofSchedule_iff]
    decide
  rw [stamp, inc, keep 1 (by decide)]
  have shared : state.holds 1 9 .shared := by
    rw [state, holds_ofSchedule_iff]
    decide
  simp [locks, shared, holds_five]
  exact ⟨rfl, rfl, rfl⟩

end Cslib.Databases.WaitDieTests
