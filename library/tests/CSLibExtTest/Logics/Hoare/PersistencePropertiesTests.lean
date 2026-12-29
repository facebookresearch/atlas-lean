/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Hoare.PersistenceProperties

/-! # Tests for persistence properties of file systems

A one-block disk holds the latest value `2` and the earlier value `1`. With every crash outcome
permitted, a recovery that leaves the disk as it is, and the block's value observed, the
condition "the block reads `1` or `2`" is a persistence property and "the block reads `2`" is
not. After a sync, "the block reads `2`" is one.
-/

set_option autoImplicit false

namespace Cslib.Hoare.AsyncDisk.PersistencePropertiesTests

private def disk : Disk 1 ℕ := fun _ => some ⟨2, {1}⟩

-- The classifier for the one-block disk `d`: every crash outcome is permitted, recovery leaves
-- the disk as it is, and the block's value is observed.
private abbrev qualifies (d : Disk 1 ℕ) : (Unit → Option ℕ → Prop) → Prop :=
  (persistenceProperty 1 ℕ Unit (Option ℕ) (fun _ => d) (fun _ _ => True)
    (fun crashed recovered => recovered = crashed) (fun d => read d 0)).1

-- The law, in the form stated.
private theorem qualifies_iff (d : Disk 1 ℕ) (condition : Unit → Option ℕ → Prop) :
    qualifies d condition ↔
      ∀ (history : Unit) (after : Disk 1 ℕ),
        (model 1 ℕ).crashThenRecover
          (fun crashed recovered => True ∧ recovered = crashed) d after →
        condition history (read after 0) :=
  (persistenceProperty 1 ℕ Unit (Option ℕ) (fun _ => d) (fun _ _ => True)
    (fun crashed recovered => recovered = crashed) (fun d => read d 0)).2 condition

-- A crash leaves the block with the latest value or the earlier one.
example : qualifies disk fun _ o => o = some 1 ∨ o = some 2 := by
  rw [qualifies_iff]
  rintro - after ⟨crashed, hcrash, -, rfl⟩
  obtain ⟨v, hv, hc⟩ := hcrash 0
  have hr : read after 0 = some v := by
    change (after 0).map Block.latest = some v
    rw [hc]
    rfl
  rw [hr]
  rcases hv with rfl | hv
  · exact Or.inr rfl
  · rw [Finset.mem_singleton.mp hv]
    exact Or.inl rfl

-- A crash can leave the earlier value, so the latest value does not persist.
example : ¬ qualifies disk fun _ o => o = some 2 := by
  rw [qualifies_iff]
  intro h
  have hcrash : Crash disk (fun _ => some ⟨1, ∅⟩) := fun _ =>
    ⟨1, Or.inr (Finset.mem_singleton_self 1), rfl⟩
  have h1 := h () (fun _ => some ⟨1, ∅⟩) ⟨_, hcrash, trivial, rfl⟩
  exact absurd h1 (by decide)

-- After a sync, a crash leaves the latest value.
example : qualifies (sync disk) fun _ o => o = some 2 := by
  rw [qualifies_iff]
  rintro - after ⟨crashed, hcrash, -, rfl⟩
  rw [(crash_sync_iff disk _).mp hcrash]
  rfl

end Cslib.Hoare.AsyncDisk.PersistencePropertiesTests
