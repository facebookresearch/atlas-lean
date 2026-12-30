/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.TinyPointer

/-!
Examples of dereference tables: the table on the keys `Fin n` that gives each key its own slot
with the empty tiny pointer is correct under every load factor and has fixed-size tiny pointers
of length `0`; a run that allocates and then frees a key leaves it absent; and one allocation is
a valid use of a single slot under load factor `1`. A table that fails every allocation skips the
later free of the key.
-/

namespace Cslib.Algorithms.Lean.TinyPointer.Tests

open Cslib.Algorithms.Lean.TinyPointer

/-- The table on the keys `Fin n` in which key `k` always gets slot `k` and the empty tiny
pointer. -/
def ownSlotTable (n : ℕ) : DereferenceTable (Fin n) Unit Unit n where
  create _ := ()
  allocate _ _ _ := some ([], ())
  free _ _ _ _ := ()
  dereference _ k _ := k

-- Distinct keys get distinct slots, whatever the operations.
example (n : ℕ) (δ : ℝ) : (ownSlotTable n).IsCorrect δ := by
  rw [DereferenceTable.isCorrect_iff]
  intro _ _ _ k₁ k₂ _ _ hne _ _
  exact hne

-- Every tiny pointer is the empty bit string.
example (n : ℕ) (δ : ℝ) : (ownSlotTable n).IsFixedSize δ 0 := by
  rw [DereferenceTable.isFixedSize_iff]
  intro _ _ _ _ p st h
  simp only [ownSlotTable, Option.some.injEq, Prod.mk.injEq] at h
  simp [← h.1]

-- Allocating and then freeing a key leaves it absent.
example (n : ℕ) (k : Fin n) :
    ((ownSlotTable n).run () [.allocate k, .free k]).pointer k = none := by
  rw [show [Op.allocate k, Op.free k] = ([] ++ [Op.allocate k]) ++ [Op.free k] from rfl,
    DereferenceTable.run_append_singleton, DereferenceTable.run_append_singleton,
    DereferenceTable.run_nil, DereferenceTable.step_allocate]
  simp [ownSlotTable, DereferenceTable.step_free]

/-- The table on the keys `Fin n` that fails every allocation. -/
def failTable (n : ℕ) : DereferenceTable (Fin n) Unit Unit n where
  create _ := ()
  allocate _ _ _ := none
  free _ _ _ _ := ()
  dereference _ k _ := k

-- After a failed allocation, the later free of the same key is skipped: the run ends in the new
-- table.
example (n : ℕ) (k : Fin n) :
    (failTable n).run () [.allocate k, .free k] = (failTable n).run () [] := by
  rw [show [Op.allocate k, Op.free k] = ([] ++ [Op.allocate k]) ++ [Op.free k] from rfl,
    DereferenceTable.run_append_singleton, DereferenceTable.run_append_singleton,
    DereferenceTable.step_allocate]
  simp [failTable, DereferenceTable.step_free, DereferenceTable.run_nil]

-- One allocation is a valid use of a single slot under load factor `1`.
example : IsValidUse 0 1 [Op.allocate (0 : Fin 1)] := by
  rw [isValidUse_iff]
  intro i hi
  have hi0 : i = 0 := by simpa using hi
  subst hi0
  refine ⟨fun k _ ↦ by simp [userKeys_nil], fun k hk ↦ by simp at hk, ?_⟩
  rw [show List.take (0 + 1) [Op.allocate (0 : Fin 1)] = [] ++ [Op.allocate 0] from rfl,
    (userKeys_append _ _).1, userKeys_nil]
  simp

end Cslib.Algorithms.Lean.TinyPointer.Tests
