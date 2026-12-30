/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Concurrency.Deadlock
public import CSLibExt.Databases.TwoPhaseLocking
public import Mathlib.Logic.Function.Basic

/-!
# Wound-wait for exclusive locks

A smaller timestamp means an older transaction. A conflict records a request for an
exclusive lock held by another transaction. Its resolution either restarts the holder
or leaves the request pending. Granting a lock is a separate operation.
-/

@[expose] public section

namespace Cslib.Databases.WoundWait

open Cslib.Algorithms.Concurrency.Deadlock

/-- A state of transactions `T` with distinct timestamps in `D` and exclusive locks on
items `X`. The allocation snapshot gives each item at most one holder and records outstanding
requests for items the requester does not hold. The linear order on timestamps is
required by the model for conflict resolution.

Source: A. Silberschatz, H. F. Korth and S. Sudarshan, Database System Concepts, 7th ed.,
Chapter 18 companion slides, slides 18.3–18.4, 18.15, 18.23 and 18.39.
https://www.db-book.com/slides-dir/PDF-dir/ch18.pdf (not read; unverified). -/
structure State (T D X : Type*) [_order : LinearOrder D] extends AllocState T X where
  /-- The original timestamps, with smaller values denoting older transactions. -/
  stamp : T ↪ D
  /-- The number of the current attempt of each transaction. -/
  attempt : T → ℕ

variable {T D X : Type*} [LinearOrder D]

/-- The holder of the exclusive lock on `a` can perform either access on `a`.
No other transaction can read or write it under that lock.

Source: A. Silberschatz, H. F. Korth and S. Sudarshan, Database System Concepts, 7th ed.,
Chapter 18 companion slides, slides 18.3–18.4, 18.15, 18.23 and 18.39.
https://www.db-book.com/slides-dir/PDF-dir/ch18.pdf (not read; unverified). -/
def State.CanAccess (S : State T D X) (t : T) (a : X) (op : Access) : Prop :=
  S.holder a = some t ∧ LockMode.exclusive.Covers op.mode

/-- For transactions numbered by `Fin n`, access to one item agrees with `HoldsBefore`
at the end of the schedule that records just its current exclusive acquisition, if any. -/
theorem State.canAccess_iff_holdsBefore {n : ℕ} (S : State (Fin n) D X) (t : Fin n)
    (a : X) (op : Access) :
    S.CanAccess t a op ↔
      let locks := (S.holder a).toList.map (fun u => Action.lock u a .exclusive)
      HoldsBefore locks t a op.mode locks.length := by
  cases e : S.holder a <;> simp [CanAccess, e, HoldsBefore, LockMode.Covers]

/-- A transaction requests an exclusive lock on an item currently held by a different
transaction.

Source: A. Silberschatz, H. F. Korth and S. Sudarshan, Database System Concepts, 7th ed.,
Chapter 18 companion slides, slides 18.3–18.4, 18.15, 18.23 and 18.39.
https://www.db-book.com/slides-dir/PDF-dir/ch18.pdf (not read; unverified). -/
structure Conflict (S : State T D X) where
  /-- The item requested. -/
  item : X
  /-- The requester. -/
  requester : T
  /-- The transaction holding the item. -/
  holder : T
  /-- The lock is currently held by the specified transaction. -/
  owned : S.holder item = some holder
  /-- The requester and holder are distinct. -/
  distinct : requester ≠ holder

variable {S : State T D X}

/-- An older requester ends the holder's attempt, releases all its locks and starts its
next attempt with the same timestamp. Waits involving the ended attempt disappear.
Otherwise the request remains pending on this item and both attempts continue.

Source: A. Silberschatz, H. F. Korth and S. Sudarshan, Database System Concepts, 7th ed.,
Chapter 18 companion slides, slides 18.3–18.4, 18.15, 18.23 and 18.39.
https://www.db-book.com/slides-dir/PDF-dir/ch18.pdf (not read; unverified). -/
noncomputable def Conflict.resolve (c : Conflict S) : State T D X := by
  classical
  exact if S.stamp c.requester < S.stamp c.holder then
    { S with
      holder := fun a => if S.holder a = some c.holder then none else S.holder a
      attempt := Function.update S.attempt c.holder (S.attempt c.holder + 1)
      requests := fun t a => S.requests t a ∧ t ≠ c.holder ∧ ¬ (t = c.requester ∧ a = c.item)
      requests_not_held := by
        intro t a h
        split
        · simp
        · exact S.requests_not_held t a h.1 }
  else
    { S with
      requests := fun t a => S.requests t a ∨ (t = c.requester ∧ a = c.item)
      requests_not_held := by
        rintro t a (h | ⟨rfl, rfl⟩)
        · exact S.requests_not_held t a h
        · simp [c.owned, c.distinct.symm] }

/-- Exactly the holder can read or write the contested item before resolution. Timestamps
are preserved. An older requester causes only the holder to restart, releases precisely
its locks and does not wait for it. A younger requester waits for the item with every
attempt and lock unchanged. -/
theorem Conflict.branches (c : Conflict S) :
    let Z := c.resolve
    (∀ t op, S.CanAccess t c.item op ↔ t = c.holder) ∧
    Z.stamp = S.stamp ∧
    (S.stamp c.requester < S.stamp c.holder →
      Z.attempt c.holder = S.attempt c.holder + 1 ∧
      (∀ t, t ≠ c.holder → Z.attempt t = S.attempt t) ∧
      (∀ a, S.holder a = some c.holder → Z.holder a = none) ∧
      (∀ a, S.holder a ≠ some c.holder → Z.holder a = S.holder a) ∧
      ¬ Z.requests c.requester c.item ∧ ¬ Z.WaitsFor c.requester c.holder) ∧
    (S.stamp c.holder < S.stamp c.requester →
      Z.attempt = S.attempt ∧ Z.holder = S.holder ∧
      Z.requests c.requester c.item ∧ Z.WaitsFor c.requester c.holder) := by
  classical
  refine ⟨?_, ?_⟩
  · intro t op
    simp [State.CanAccess, c.owned, LockMode.Covers, eq_comm]
  · rcases lt_or_gt_of_ne (S.stamp.injective.ne c.distinct) with h | h
    · simp +contextual [resolve, h, not_lt.mpr h.le, AllocState.WaitsFor]
    · simp only [resolve, not_lt.mpr h.le, ↓reduceIte, h, false_implies, true_implies,
        true_and]
      exact ⟨Or.inr trivial, c.item, Or.inr ⟨rfl, rfl⟩, c.owned⟩

end Cslib.Databases.WoundWait
