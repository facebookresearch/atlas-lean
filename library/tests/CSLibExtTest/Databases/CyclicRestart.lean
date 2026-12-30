/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.CyclicRestart

/-! # Waiting, tied priorities and repeated aborts -/

namespace Cslib.Databases.CyclicRestart.Tests

private def request (p : ℕ) : PriorityLock ℕ ℕ ℕ := ⟨0, 7, .shared, p⟩

private def holder (i : ℕ) : PriorityLock ℕ ℕ ℕ := ⟨i + 1, 7, .exclusive, i⟩

example : (request 2).response (holder 1) = .wait :=
  (PriorityLock.response_eq_wait_iff _ _).mpr ⟨⟨by decide, rfl, .inr rfl⟩, by decide⟩

example : (request 0).response (holder 1) = .abort :=
  (PriorityLock.response_eq_abort_iff _ _).mpr ⟨⟨by decide, rfl, .inr rfl⟩, by decide⟩

-- Same owner, different items, and two readers each rule out a conflict.
example : ¬ (request 0).Conflicts ⟨0, 7, .exclusive, 1⟩ ∧
    ¬ (request 0).Conflicts ⟨1, 8, .exclusive, 1⟩ ∧
    ¬ (request 0).Conflicts ⟨1, 7, .shared, 1⟩ := by
  simp [PriorityLock.Conflicts, request]

example : PriorityLock.Conflicts (T := Fin 2) (X := ℕ) (P := ℕ)
    ⟨0, 7, .exclusive, 0⟩ ⟨1, 7, .shared, 0⟩ :=
  (PriorityLock.conflicts_iff_op_conflicts (n := 2) (X := ℕ)
    ⟨0, 0, .write, 7⟩ ⟨1, 1, .read, 7⟩ 0 0).mpr (by decide)

-- Priority increases on every retry, but each new holder has the same priority as the request.
private def run (i : ℕ) : LockAttempt ℕ ℕ ℕ where
  txn := 0
  priority := i
  start := 2 * i
  finish := 2 * i + 1
  ordered := Nat.le_succ _
  terminal := some (request i, holder i)
  linked := by
    intro r h eq
    cases eq
    exact ⟨rfl, rfl⟩

private theorem cyclic : CyclicRestart 0 run := by
  intro i
  refine ⟨rfl, ?_, request i, holder i, rfl, ?_⟩
  · change 2 * i + 1 < 2 * (i + 1)
    omega
  · rw [PriorityLock.response_eq_abort_iff]
    exact ⟨⟨Nat.zero_ne_add_one i, rfl, .inr rfl⟩, lt_irrefl i⟩

example : StrictMono (fun i => (run i).start) ∧ ∀ i, (run i).terminal ≠ none :=
  ⟨cyclic.never_completes.1, fun i => (cyclic.never_completes.2 i).1⟩

end Cslib.Databases.CyclicRestart.Tests
