/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.GarbageCollection.RecursiveCopying.Resources

/-! Executable boundary checks, a shared-DAG witness and compiled proof diagnostics. -/

@[expose] public section

namespace Cslib.GarbageCollection.RecursiveCopying.Tests

/-- A shared DAG: leaf at 0, list tail at 1, list root at 2. -/
def sharedHeap : Heap := fun a =>
  if a = 0 then some (.atom 1, .atom 0) else
  if a = 1 then some (.cell 0, .atom 0) else
  if a = 2 then some (.cell 0, .cell 1) else none

def sharedValue : Value :=
  .cons (.cons (.atom 1) (.atom 0))
    (.cons (.cons (.atom 1) (.atom 0)) (.atom 0))

theorem shared_represents : Represents sharedHeap (.cell 2) sharedValue := by
  apply Represents.cons (p := .cell 0) (q := .cell 1)
  · rfl
  · exact .cons rfl (.atom 1) (.atom 0)
  · exact .cons rfl (.cons rfl (.atom 1) (.atom 0)) (.atom 0)

def copiedShared : CopyResult :=
  ⟨write (write (write (write sharedHeap 3 (.atom 1, .atom 0))
    4 (.atom 1, .atom 0)) 5 (.cell 4, .atom 0)) 6 (.cell 3, .cell 5), 7, .cell 6⟩

/-- Nonvacuity: the executable collector actually produces this result. -/
theorem copy_shared_runs : copy sharedHeap 0 4 sharedHeap 3 (.cell 2) =
    some copiedShared := by rfl

theorem copied_shared_represents :
    Represents copiedShared.heap copiedShared.root sharedValue := by
  apply copy_preserves (src := sharedHeap) (mark := 0) _ copy_shared_runs _ shared_represents
  · intro a p q ha
    omega
  · intro a ha
    omega

/-- The copied aliases have different addresses despite equal tree contents. -/
theorem sharing_not_preserved :
    sharedHeap 2 = some (.cell 0, .cell 1) ∧
    sharedHeap 1 = some (.cell 0, .atom 0) ∧
    copiedShared.heap 6 = some (.cell 3, .cell 5) ∧
    copiedShared.heap 5 = some (.cell 4, .atom 0) ∧
    (Ptr.cell 3 ≠ Ptr.cell 4) := by decide

/-- Zero fuel fails even on an atom. -/
example : copy sharedHeap 0 0 sharedHeap 3 (.atom 1) = none := rfl

/-- One unit of fuel suffices for an atom without allocating. -/
example : copy sharedHeap 0 1 sharedHeap 3 (.atom 1) =
    some ⟨sharedHeap, 3, .atom 1⟩ := rfl

/-- An old cell is retained without traversing its children. -/
example : copy sharedHeap 3 1 sharedHeap 3 (.cell 2) =
    some ⟨sharedHeap, 3, .cell 2⟩ := rfl

/-- A missing new cell cannot be copied. -/
example : copy sharedHeap 0 1 sharedHeap 3 (.cell 9) = none := rfl

/-- A destination frontier already occupied by a cell is rejected. -/
example : copy sharedHeap 0 2 sharedHeap 0 (.cell 0) = none := rfl

/-- A fresh frontier below the mark is rejected for a new-cell allocation. -/
example : copy (fun _ => some (.atom 1, .atom 0)) 2 2 (fun _ => none) 0 (.cell 2) =
    none := rfl

/-- The concrete successful run attains the unfolded tree allocation bound. -/
example : copiedShared.next = 3 + sharedValue.cells := rfl

end Cslib.GarbageCollection.RecursiveCopying.Tests

#print axioms Cslib.GarbageCollection.RecursiveCopying.collect_preserves

#print axioms Cslib.GarbageCollection.RecursiveCopying.collect_frame

#print axioms Cslib.GarbageCollection.RecursiveCopying.represents_unique

#print axioms Cslib.GarbageCollection.RecursiveCopying.relocation_preserves

#print axioms Cslib.GarbageCollection.RecursiveCopying.copy_collect

#print axioms Cslib.GarbageCollection.RecursiveCopying.copy_preserves

#print axioms Cslib.GarbageCollection.RecursiveCopying.copy_complete

#print axioms Cslib.GarbageCollection.RecursiveCopying.copy_complete_preserves

#print axioms Cslib.GarbageCollection.RecursiveCopying.Tests.sharing_not_preserved
