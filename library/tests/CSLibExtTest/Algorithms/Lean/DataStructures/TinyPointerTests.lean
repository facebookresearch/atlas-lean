/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.TinyPointer
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
Examples of dereference tables: the table on the keys `Fin n` that gives each key its own slot
with the empty tiny pointer is correct under every load factor and has fixed-size tiny pointers
of length `0`; a run that allocates and then frees a key leaves it absent; and one allocation is
a valid use of a single slot under load factor `1`. A table that fails every allocation skips the
later free of the key, and its tiny pointers have expected size `0`. For one key, one slot and load
factor `1`, a table whose tiny pointer is empty or one bit long, depending on a random bit, has
expected size `1` under the Dirac measure at the bit that gives length `1`. If the length is not
measurable, no bound on the expected size of this table holds.
-/

namespace Cslib.Algorithms.Lean.TinyPointer.Tests

open Cslib.Algorithms.Lean.TinyPointer
open MeasureTheory
open scoped ENNReal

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

-- A table that fails every allocation has tiny pointers of expected size `0`.
example (n : ℕ) (δ : ℝ) (μ : Measure Unit) [IsProbabilityMeasure μ] :
    (failTable n).HasExpectedSize μ δ 0 := by
  rw [DereferenceTable.hasExpectedSize_iff]
  exact ⟨inferInstance, fun ops k _ ↦ by simp [DereferenceTable.pointerLength_eq, failTable]⟩

/-- One allocation is a valid use of a single slot under load factor `1`. -/
theorem isValidUse_allocate : IsValidUse 0 1 [Op.allocate (0 : Fin 1)] := by
  rw [isValidUse_iff]
  intro i hi
  have hi0 : i = 0 := by simpa using hi
  subst hi0
  refine ⟨fun k _ ↦ by simp [userKeys_nil], fun k hk ↦ by simp at hk, ?_⟩
  rw [show List.take (0 + 1) [Op.allocate (0 : Fin 1)] = [] ++ [Op.allocate 0] from rfl,
    (userKeys_append _ _).1, userKeys_nil]
  simp

/-- The table for one key and one slot whose tiny pointer is the bit string `[true]` if the random
bit is `true`, and the empty one if it is `false`. -/
def bitTable : DereferenceTable (Fin 1) Bool Unit 1 where
  create _ := ()
  allocate r _ _ := some (if r then [true] else [], ())
  free _ _ _ _ := ()
  dereference _ k _ := k

/-- The tiny pointer of `bitTable` has length `1` for the random bit `true` and `0` for `false`. -/
theorem pointerLength_bitTable (r : Bool) (ops : List (Op (Fin 1))) (k : Fin 1) :
    bitTable.pointerLength r ops k = if r then 1 else 0 := by
  cases r <;> simp [DereferenceTable.pointerLength_eq, bitTable]

-- If every set of random bits is measurable, then under load factor `1` and the Dirac measure at
-- `true` the expected size is at most `s` exactly if `1 ≤ s`.
example (s : ℝ≥0∞) : bitTable.HasExpectedSize (Measure.dirac true) 0 s ↔ 1 ≤ s := by
  rw [DereferenceTable.hasExpectedSize_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨inferInstance, fun ops k _ ↦ ⟨.of_discrete, ?_⟩⟩⟩
  · simpa [pointerLength_bitTable] using (h.2 [] 0 isValidUse_allocate).2
  · simpa [pointerLength_bitTable] using h

-- If only the empty set and the whole space are measurable, then the length is not measurable. Its
-- lower integral under the Dirac measure at `true` is `0`, although the length at `true` is `1`.
-- Under load factor `1` the expected size is not at most `0`, nor at most any other `s`, because
-- `HasExpectedSize` requires a measurable length.
example (s : ℝ≥0∞) :
    letI : MeasurableSpace Bool := ⊥
    ∫⁻ r, (bitTable.pointerLength r [] 0 : ℝ≥0∞) ∂Measure.dirac true = 0 ∧
      ¬ bitTable.HasExpectedSize (Measure.dirac true) 0 s := by
  let : MeasurableSpace Bool := ⊥
  constructor
  · obtain ⟨g, hg, hle, h⟩ := exists_measurable_le_lintegral_eq (Measure.dirac true)
      fun r : Bool ↦ (bitTable.pointerLength r [] 0 : ℝ≥0∞)
    obtain ⟨c, rfl⟩ := eq_const_of_measurable_bot hg
    have hc : c = 0 := by simpa [pointerLength_bitTable] using hle false
    rw [h, hc, lintegral_zero]
  · rw [DereferenceTable.hasExpectedSize_iff]
    intro h
    obtain ⟨g, hg, hfg⟩ := (h.2 [] 0 isValidUse_allocate).1
    obtain ⟨c, rfl⟩ := eq_const_of_measurable_bot hg
    obtain ⟨t, hst, ht, ht0⟩ := exists_measurable_superset_of_null (ae_iff.1 hfg)
    rcases MeasurableSpace.measurableSet_bot_iff.1 ht with rfl | rfl
    · have hc (r : Bool) : (bitTable.pointerLength r [] 0 : ℝ≥0∞) = c := by
        by_contra hr
        exact hst hr
      simpa [pointerLength_bitTable] using (hc true).trans (hc false).symm
    · simp at ht0

end Cslib.Algorithms.Lean.TinyPointer.Tests
