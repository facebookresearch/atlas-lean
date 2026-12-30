/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.TwoPhaseLocking
public import Mathlib.Order.Monotone.Basic

/-! # Cyclic restart under priority-based deadlock prevention -/

@[expose] public section

namespace Cslib.Databases

/-- A requested or held lock, including the priority of the transaction's current attempt. -/
structure PriorityLock (T X P : Type*) where
  /-- The transaction requesting or holding the lock. -/
  txn : T
  /-- The item to lock. -/
  item : X
  /-- Shared for reading, exclusive for writing. -/
  mode : LockMode
  /-- Priority assigned when the attempt starts. -/
  priority : P

variable {T X P : Type*}

namespace PriorityLock

/-- Two locks conflict when the transactions differ, the item is the same, and at least
one mode is exclusive. -/
def Conflicts (request held : PriorityLock T X P) : Prop :=
  request.txn ≠ held.txn ∧ request.item = held.item ∧
    (request.mode = .exclusive ∨ held.mode = .exclusive)

/-- For the lock modes required by two operations, conflict coincides with `Op.Conflicts`
regardless of the assigned priorities. -/
theorem conflicts_iff_op_conflicts {n : ℕ} (a b : Op n X) (p q : P) :
    Conflicts ⟨a.txn, a.item, a.access.mode, p⟩ ⟨b.txn, b.item, b.access.mode, q⟩ ↔
      a.Conflicts b := by
  cases ha : a.access <;> cases hb : b.access <;>
    simp [Conflicts, Op.Conflicts, ha, hb, Access.mode]

/-- The result of comparing a request against one held lock. -/
inductive Response
  /-- This lock does not block the request. -/
  | compatible
  /-- The requester may wait for this holder. -/
  | wait
  /-- Abort the requesting attempt. -/
  | abort

variable [Preorder P] (request held : PriorityLock T X P)

/-- On a conflict the requester may wait only with strictly higher priority.
All other conflicts, including priority ties, abort the requester. -/
noncomputable def response : Response := by
  classical
  exact if request.Conflicts held then
    if held.priority < request.priority then .wait else .abort
  else .compatible

/-- The requester waits exactly on a conflict with a strictly lower-priority holder. -/
theorem response_eq_wait_iff : request.response held = .wait ↔
    request.Conflicts held ∧ held.priority < request.priority := by
  unfold response
  split_ifs <;> simp_all

/-- The request is aborted exactly on a conflict in which the requester fails to
outrank the holder. -/
theorem response_eq_abort_iff : request.response held = .abort ↔
    request.Conflicts held ∧ ¬ held.priority < request.priority := by
  unfold response
  split_ifs <;> simp_all

end PriorityLock

/-- One attempt, observed from its start through completion or a final lock request. -/
structure LockAttempt (T X P : Type*) where
  /-- The transaction executing the attempt. -/
  txn : T
  /-- The priority assigned by the system at the start of this attempt. -/
  priority : P
  /-- Start time of the attempt. -/
  start : ℕ
  /-- Time of its final observation. -/
  finish : ℕ
  /-- The last observation cannot precede the start. -/
  ordered : start ≤ finish
  /-- `none` records completion. Otherwise the pair gives the final request and held lock. -/
  terminal : Option (PriorityLock T X P × PriorityLock T X P)
  /-- The final request is made by this transaction with this attempt's assigned priority. -/
  linked : ∀ r h, terminal = some (r, h) → r.txn = txn ∧ r.priority = priority

variable [Preorder P]

/-- A transaction suffers cyclic restart (livelock) when every attempt in its infinite
sequence ends in a lock request that the priority scheduler aborts, and the next attempt
starts strictly after that abort. Priorities are assigned at the start of each attempt
and may change at each restart.

The requester conflicts with another transaction holding a lock on the same item when
at least one lock is exclusive. On conflict, strictly higher requester priority permits
waiting. Otherwise the requester aborts, including on ties.

Source: [P. A. Bernstein, V. Hadzilacos and N. Goodman, *Concurrency Control and Recovery in
Database Systems* (§3.2, p. 50, conflicting locks, and §3.11, pp. 84–85, priority comparison
and cyclic restart)][bernstein1987concurrency] (not read; unverified)
-/
def CyclicRestart (t : T) (run : ℕ → LockAttempt T X P) : Prop :=
  ∀ i, (run i).txn = t ∧ (run i).finish < (run (i + 1)).start ∧
    ∃ r h, (run i).terminal = some (r, h) ∧ r.response h = .abort

/-- In a cyclic restart, start times strictly increase and no attempt completes.
Every final request is by the given transaction and conflicts with a holder whom
the assigned priority of that attempt fails to outrank. -/
theorem CyclicRestart.never_completes {t : T} {run : ℕ → LockAttempt T X P}
    (h : CyclicRestart t run) :
    StrictMono (fun i => (run i).start) ∧
      ∀ i, (run i).terminal ≠ none ∧ ∃ r held, (run i).terminal = some (r, held) ∧
        r.txn = t ∧ r.Conflicts held ∧ ¬ held.priority < (run i).priority := by
  refine ⟨strictMono_nat_of_lt_succ fun i => (run i).ordered.trans_lt (h i).2.1, ?_⟩
  intro i
  obtain ⟨ht, _, r, held, hp, abort⟩ := h i
  obtain ⟨owner, assigned⟩ := (run i).linked r held hp
  obtain ⟨conflict, low⟩ := (r.response_eq_abort_iff held).mp abort
  rw [assigned] at low
  exact ⟨hp ▸ Option.some_ne_none _, r, held, hp, owner.trans ht, conflict, low⟩

end Cslib.Databases
