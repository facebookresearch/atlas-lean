/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.TwoPhaseLocking

/-!
# Wait-die for exclusive-lock conflicts

Timestamps belong to transactions and persist across attempts. A conflict either leaves the
request pending with the state unchanged or ends the requester's attempt and releases its locks.
-/

@[expose] public section

namespace Cslib.Databases

/-- A lock state records distinct timestamps for transactions, their current attempt
numbers and the modes covered by their locks on each item. An exclusive lock permits
both reads and writes and excludes locks by other transactions.

Source: A. Silberschatz, H. F. Korth and S. Sudarshan, Database System Concepts, 7th ed.,
Chapter 18 companion slides, slides 18.3–18.4, 18.15, 18.23 and 18.39.
https://www.db-book.com/slides-dir/PDF-dir/ch18.pdf (not read; unverified). -/
structure LockState (T X D : Type*) where
  /-- The timestamp of each transaction. -/
  timestamp : T ↪ D
  /-- The number of the current attempt of each transaction. -/
  attempt : T → ℕ
  /-- The transaction holds a lock on the item covering the indicated mode. -/
  holds : T → X → LockMode → Prop
  /-- An exclusive lock also covers shared access. -/
  shared_of_exclusive : ∀ t x, holds t x .exclusive → holds t x .shared
  /-- Different transactions can hold locks on the same item only in shared mode. -/
  compatible : ∀ x t u m k, t ≠ u → holds t x m → holds u x k → m = .shared ∧ k = .shared

/-- The response to an exclusive-lock conflict, including the resulting lock state. -/
inductive WaitDieResult (T X D : Type*) where
  /-- The request remains pending. -/
  | pending (state : LockState T X D)
  /-- The indicated transaction has been rolled back and starts its next attempt. -/
  | restarted (txn : T) (state : LockState T X D)

namespace LockState

variable {T X D : Type*} (s : LockState T X D)

/-- An exclusive holder can read or write the item. No distinct transaction holds a
lock of either mode on it. -/
theorem exclusive_access {h : T} {x : X} (held : s.holds h x .exclusive) :
    (∀ a : Access, s.holds h x a.mode) ∧ ∀ t, t ≠ h → ∀ m, ¬ s.holds t x m := by
  constructor
  · intro a
    cases a
    · exact s.shared_of_exclusive h x held
    · exact held
  · intro t hne m ht
    cases (s.compatible x t h m .exclusive hne ht held).2

variable {n : ℕ}

/-- The lock state immediately before position $p$ of a schedule legal at that position,
with the given distinct timestamps and attempt numbers. -/
def ofSchedule (as : List (Action n X)) (p : ℕ) (legal : LegalAt as p)
    (stamp : Fin n ↪ D) (attempt : Fin n → ℕ) : LockState (Fin n) X D where
  timestamp := stamp
  attempt := attempt
  holds t x m := HoldsBefore as t x m p
  shared_of_exclusive := by
    rintro t x ⟨q, hq, ⟨m, hm, _⟩, hu⟩
    exact ⟨q, hq, ⟨m, hm, by cases m <;> simp [LockMode.Covers]⟩, hu⟩
  compatible := legal

/-- A lock covers a given mode in the state obtained from a legal schedule position
exactly when the schedule records that coverage just before the position. -/
theorem holds_ofSchedule_iff (as : List (Action n X)) (p : ℕ) (legal : LegalAt as p)
    (stamp : Fin n ↪ D) (attempt : Fin n → ℕ) (t : Fin n) (x : X) (m : LockMode) :
    (ofSchedule as p legal stamp attempt).holds t x m ↔ HoldsBefore as t x m p :=
  Iff.rfl

variable [LinearOrder D]

/-- Wait-die resolves an exclusive request by $r$ for an item $x$ held exclusively by a
different transaction $h$. These hypotheses specify the conflict. Only the timestamps
enter the decision. An older requester (smaller timestamp) waits with the state unchanged.
Otherwise the requester releases all its locks and starts its next attempt with its
original timestamp. Other transactions retain their locks and attempt numbers.

Source: A. Silberschatz, H. F. Korth and S. Sudarshan, Database System Concepts, 7th ed.,
Chapter 18 companion slides, slides 18.3–18.4, 18.15, 18.23 and 18.39.
https://www.db-book.com/slides-dir/PDF-dir/ch18.pdf (not read; unverified). -/
def waitDie (r h : T) (x : X) (_hne : r ≠ h) (_held : s.holds h x .exclusive) :
    WaitDieResult T X D :=
  letI := s.timestamp.injective.decidableEq
  if s.timestamp r < s.timestamp h then .pending s else
    .restarted r
      { timestamp := s.timestamp
        attempt := Function.update s.attempt r (s.attempt r + 1)
        holds := fun t y m => t ≠ r ∧ s.holds t y m
        shared_of_exclusive := fun t y ht => ⟨ht.1, s.shared_of_exclusive t y ht.2⟩
        compatible := fun y t u m k htu ht hu => s.compatible y t u m k htu ht.2 hu.2 }

variable {s} {r h : T} {x : X}

/-- An older requester waits for the distinct exclusive holder. Neither transaction
rolls back and the entire lock state is unchanged. -/
theorem waitDie_of_older (hne : r ≠ h) (held : s.holds h x .exclusive)
    (hage : s.timestamp r < s.timestamp h) :
    s.waitDie r h x hne held = .pending s := by
  rw [waitDie, ite_eq_left hage]

/-- If the requester is not older than the distinct exclusive holder, the holder is older.
Wait-die rolls back the requester, advances only its attempt number and removes exactly
its locks. All timestamps stay unchanged. -/
theorem waitDie_of_not_older (hne : r ≠ h) (held : s.holds h x .exclusive)
    (hage : ¬ s.timestamp r < s.timestamp h) :
    s.timestamp h < s.timestamp r ∧
      ∃ s', s.waitDie r h x hne held = .restarted r s' ∧
        s'.timestamp = s.timestamp ∧ s'.attempt r = s.attempt r + 1 ∧
        (∀ t, t ≠ r → s'.attempt t = s.attempt t) ∧
        ∀ t y m, s'.holds t y m ↔ t ≠ r ∧ s.holds t y m := by
  refine ⟨(lt_or_gt_of_ne (s.timestamp.injective.ne hne)).resolve_left hage, ?_⟩
  let := s.timestamp.injective.decidableEq
  rw [waitDie, ite_eq_right hage]
  exact ⟨_, rfl, rfl, Function.update_self .., fun _ ht => Function.update_of_ne ht _ _,
    fun _ _ _ => Iff.rfl⟩

end LockState

end Cslib.Databases
