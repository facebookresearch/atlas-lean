/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ViewSerializability

/-!
# Tests for the reads-from relation and view serializability

One data item (`Unit`) and three transactions `0, 1, 2`.
* In the blind-write schedule `r₀(x) w₁(x) w₀(x) w₂(x)`, transaction `0` reads the initial value
  and `w₂(x)` is the final write; the schedule is view equivalent to the serial schedule
  `r₀(x) w₀(x) w₁(x) w₂(x)`, so it is view serializable.
* Swapping a read and a write of different transactions changes the reads-from relation.
* A transaction that reads an item after writing it reads from itself in no triple.
* The empty schedule is view serializable, and in it the final transaction reads every item from
  the initial one.
-/

@[expose] public section

namespace Cslib.Databases.ViewSerializabilityTests

open Cslib.Databases

-- Statement pins.
example {n : ℕ} {X : Type*} (s : List (Op n X)) (i : Fin n) (x : X) :
    FinalWrite s i x ↔ ReadsFrom s (.txn i) x .final :=
  Iff.rfl

example {n : ℕ} {X : Type*} (s s' : List (Op n X)) :
    ViewEquiv s s' ↔ s.Perm s' ∧ ∀ a x b, ReadsFrom s a x b ↔ ReadsFrom s' a x b :=
  Iff.rfl

example {n : ℕ} {X : Type*} (s : List (Op n X)) :
    ViewSerializable s ↔ ∃ s', IsSerial s' ∧ ViewEquiv s s' :=
  Iff.rfl

/-- `r₀(x)`: transaction `0` reads `x`. -/
def r0 : Op 3 Unit := ⟨0, 0, .read, ()⟩

/-- `w₀(x)`: transaction `0` writes `x`. -/
def w0 : Op 3 Unit := ⟨0, 1, .write, ()⟩

/-- `w₁(x)`: transaction `1` writes `x`. -/
def w1 : Op 3 Unit := ⟨1, 0, .write, ()⟩

/-- `w₂(x)`: transaction `2` writes `x`. -/
def w2 : Op 3 Unit := ⟨2, 0, .write, ()⟩

/-- `r₁(x)`: transaction `1` reads `x`. -/
def r1 : Op 3 Unit := ⟨1, 1, .read, ()⟩

/-- The blind-write schedule `r₀(x) w₁(x) w₀(x) w₂(x)`. -/
def blind : List (Op 3 Unit) := [r0, w1, w0, w2]

/-- The serial schedule `r₀(x) w₀(x) w₁(x) w₂(x)`. -/
def blindSerial : List (Op 3 Unit) := [r0, w0, w1, w2]

example : ReadsFrom blind .initial () (.txn 0) := by decide

example : ¬ ReadsFrom blind (.txn 1) () (.txn 0) := by decide

example : FinalWrite blind 2 () := by decide

example : ¬ FinalWrite blind 1 () := by decide

example : ¬ FinalWrite blind 0 () := by decide

-- `x` is written in `blind`, so the final transaction does not read it from the initial one.
example : ¬ ReadsFrom blind .initial () .final := by decide

example : ViewEquiv blind blindSerial := by decide

example : IsSerial blindSerial := by decide

example : ¬ IsSerial blind := by decide

/-- The blind-write schedule is view serializable. -/
theorem viewSerializable_blind : ViewSerializable blind :=
  ⟨blindSerial, by decide, by decide⟩

-- `w₀(x) r₁(x)`: transaction `1` reads `x` from transaction `0`; after the swap
-- `r₁(x) w₀(x)` it reads the initial value, so the two schedules are not view equivalent.
example : ReadsFrom [w0, r1] (.txn 0) () (.txn 1) := by decide

example : ReadsFrom [r1, w0] .initial () (.txn 1) := by decide

example : ¬ ViewEquiv [w0, r1] [r1, w0] := by decide

-- The schedule `w₁(x) r₁(x)`: transaction `1` reads `x` after its own write, and no triple of the
-- reads-from relation ends at that read.
example : ∀ a, ¬ ReadsFrom [w1, r1] a () (.txn 1) := by decide

example : FinalWrite [w1, r1] 1 () := by decide

-- An intervening write changes the source of the read.
example : ¬ ReadsFrom [w0, w2, r1] (.txn 0) () (.txn 1) := by decide

example : ReadsFrom [w0, w2, r1] (.txn 2) () (.txn 1) := by decide

-- Outside the standard model, even equal list entries occupy different positions.
example : ReadsFrom [w0, w0, r1] (.txn 0) () (.txn 1) := by decide

example : FinalWrite [w0, w0, r1] 0 () := by decide

example : ReadsFrom [r1, w0, r1] .initial () (.txn 1) := by decide

-- The empty schedule.
example : ReadsFrom ([] : List (Op 3 Unit)) .initial () .final := by decide

example : ViewSerializable ([] : List (Op 3 Unit)) :=
  ⟨[], by decide, by decide⟩

-- Nothing is read from the final transaction, and the initial transaction reads nothing.
example : ∀ (s : List (Op 3 Unit)) (b : AugmentedTxn 3), ¬ ReadsFrom s .final () b := by
  intro s b
  cases b <;> simp [ReadsFrom]

example : ∀ (s : List (Op 3 Unit)) (a : AugmentedTxn 3), ¬ ReadsFrom s a () .initial := by
  intro s a
  cases a <;> simp [ReadsFrom]

end Cslib.Databases.ViewSerializabilityTests
