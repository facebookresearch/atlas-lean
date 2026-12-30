/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.WoundWait
import Mathlib.Logic.Relation

namespace Cslib.Databases.WoundWait.Tests

open Cslib.Algorithms.Concurrency.Deadlock

-- Transaction 1 owns two items. Transaction 2 is waiting for the first one.
private def locks : State (Fin 3) (Fin 3) (Fin 5) where
  stamp := Function.Embedding.refl _
  holder := fun a => if a < 2 then some 1 else if a = 2 then some 0 else
    if a = 3 then some 2 else none
  attempt := fun _ => 4
  requests := fun r a => r = 2 ∧ a = 0
  requests_not_held := by
    rintro _ _ ⟨rfl, rfl⟩
    decide

private def wound : Conflict locks := ⟨0, 0, 1, rfl, by decide⟩
private def wait : Conflict locks := ⟨2, 1, 0, rfl, by decide⟩

example : locks.CanAccess 1 0 .read ∧ locks.CanAccess 1 0 .write :=
  ⟨(wound.branches.1 1 .read).mpr rfl, (wound.branches.1 1 .write).mpr rfl⟩

example : ¬ locks.CanAccess 0 0 .read :=
  fun h => wound.distinct ((wound.branches.1 0 .read).mp h)

example : HoldsBefore [Action.lock (1 : Fin 3) (0 : Fin 5) .exclusive] 1 0 .exclusive 1 :=
  (locks.canAccess_iff_holdsBefore 1 0 .write).mp ⟨rfl, trivial⟩

example : ¬ locks.CanAccess 1 4 .write := by
  rw [State.canAccess_iff_holdsBefore]
  simp [HoldsBefore, locks]

-- Both holdings are released. The requested item remains unassigned.
example : wound.resolve.holder 0 = none ∧ wound.resolve.holder 1 = none := by
  have h := (wound.branches.2.2.1 (by decide : (0 : Fin 3) < 1)).2.2.1
  exact ⟨h 0 rfl, h 1 rfl⟩

example : wound.resolve.holder 2 = some 0 ∧ wound.resolve.holder 3 = some 2 := by
  simp [Conflict.resolve, wound, locks]

example : wound.resolve.attempt 1 = 5 ∧ wound.resolve.attempt 0 = 4 ∧
    wound.resolve.stamp 1 = 1 := by
  simp [Conflict.resolve, wound, locks]

example : ¬ wound.resolve.requests 0 0 ∧ ¬ wound.resolve.WaitsFor 2 1 := by
  simp [Conflict.resolve, wound, locks, AllocState.WaitsFor]

-- The younger requester waits on item 2. No other request is added.
example : wait.resolve.attempt = locks.attempt ∧ wait.resolve.holder = locks.holder ∧
    wait.resolve.requests 1 2 ∧ wait.resolve.WaitsFor 1 0 :=
  wait.branches.2.2.2 (by decide : (0 : Fin 3) < 1)

example : wait.resolve.requests 2 0 ∧ ¬ wait.resolve.requests 1 3 := by
  simp [Conflict.resolve, wait, locks]

-- The two pending edges in this example are 2 → 1 and 1 → 0.
example : Relation.TransGen wait.resolve.WaitsFor ≤ (· > ·) := by
  apply Relation.transGen_minimal
  rintro r h ⟨a, hreq, hown⟩
  simp [Conflict.resolve, wait, locks] at hreq hown
  rcases hreq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hown <;> subst h <;> decide

end Cslib.Databases.WoundWait.Tests
