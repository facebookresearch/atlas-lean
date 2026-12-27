/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.GarbageCollection.RecursiveCopying.Copy

/-! A nonempty old region exercises retained children in a successful new-cell copy. -/

@[expose] public section

namespace Cslib.GarbageCollection.RecursiveCopying.OldRegionTests

def source : Heap := fun a =>
  if a = 0 then some (.atom 1, .atom 0) else
  if a = 1 then some (.cell 0, .atom 2) else none

def destination : Heap := fun a =>
  if a = 0 then some (.atom 1, .atom 0) else none

def value : Value := .cons (.cons (.atom 1) (.atom 0)) (.atom 2)

def result : CopyResult :=
  ⟨write destination 2 (.cell 0, .atom 2), 3, .cell 2⟩

theorem old_closed : OldClosed source 1 := by
  intro a p q ha hc
  have hzero : a = 0 := by omega
  subst a
  simp only [source, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
  rcases hc with ⟨rfl, rfl⟩
  exact ⟨True.intro, True.intro⟩

theorem old_agree : OldAgree source destination 1 := by
  intro a ha
  have hzero : a = 0 := by omega
  subst a
  rfl

theorem source_represents : Represents source (.cell 1) value :=
  .cons rfl (.cons rfl (.atom 1) (.atom 0)) (.atom 2)

/-- Copying the new parent retains its old child and allocates only the parent. -/
theorem copy_runs : copy source 1 2 destination 2 (.cell 1) = some result := rfl

/-- The old-region hypotheses have concrete allocated witnesses. -/
theorem old_region_nonempty :
    0 < (1 : Nat) ∧ source 0 = some (.atom 1, .atom 0) ∧
      destination 0 = source 0 := by decide

/-- Tree preservation uses the general copier theorem with a retained old child. -/
theorem result_represents : Represents result.heap result.root value :=
  copy_preserves old_closed copy_runs old_agree source_represents

/-- The general execution-frame theorem preserves the allocated old cell. -/
theorem old_cell_preserved : result.heap 0 = destination 0 :=
  (collect_frame (copy_collect copy_runs)).2 0 (by decide)

end Cslib.GarbageCollection.RecursiveCopying.OldRegionTests

#print axioms Cslib.GarbageCollection.RecursiveCopying.OldRegionTests.result_represents
#print axioms Cslib.GarbageCollection.RecursiveCopying.OldRegionTests.old_cell_preserved
