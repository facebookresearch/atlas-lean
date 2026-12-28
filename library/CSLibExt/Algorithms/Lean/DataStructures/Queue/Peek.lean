/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.Queue.Amortized
public import CSLibExt.Algorithms.Lean.DataStructures.Queue.Semantics

import all Init.Data.Queue

/-!
# Peeking at a two-list queue

`Std.Queue` can dequeue its front element, but it does not expose a way to inspect that
element and keep the queue unchanged. Normalizing a queue makes the inspection available:
when the dequeue list is empty, the enqueue list is reversed into it; otherwise the queue is
already in the desired form. Retaining the normalized queue matters, since discarding it
could repeat the same reversal at every peek.

The timed operation charges exactly for the reversal it performs. It does not charge for
allocation or compiler time.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Queue

universe u

variable {α : Type u}

/-- **Normalizing a two-list queue.** If a queue $q$ has an empty dequeue list and an
enqueue list $e$, its normal form has dequeue list the reverse of $e$ and an empty enqueue
list. If the dequeue list is nonempty, the normal form is $q$ itself. -/
def normalize (q : Std.Queue α) : Std.Queue α :=
  match q.dList with
  | [] => ⟨[], q.eList.reverse⟩
  | _ :: _ => q

/-- **Normalization preserves queue contents.** For every two-list queue $q$, the FIFO
contents of its normal form equal the FIFO contents of $q$. -/
theorem contents_normalize (q : Std.Queue α) : contents (normalize q) = contents q := by
  cases q with
  | mk eList dList =>
      cases dList with
      | nil => simp [normalize, contents]
      | cons head tail => rfl

/-- **Normalization is idempotent.** Normalizing a two-list queue $q$ twice gives the same
queue as normalizing it once. -/
theorem normalize_normalize (q : Std.Queue α) : normalize (normalize q) = normalize q := by
  cases q with
  | mk eList dList =>
      cases dList with
      | nil =>
          cases h : eList.reverse with
          | nil => simp [normalize, h]
          | cons head tail => simp [normalize, h]
      | cons head tail => rfl

/-- **The normalized dequeue list is empty exactly for an empty queue.** For every
two-list queue $q$, the dequeue list of its normal form is empty if and only if the FIFO
contents of $q$ are empty. -/
theorem dList_normalize_eq_nil_iff (q : Std.Queue α) :
    (normalize q).dList = [] ↔ contents q = [] := by
  cases q with
  | mk eList dList =>
      cases dList with
      | nil => simp [normalize, contents]
      | cons head tail => simp [normalize, contents]

/-- **Normalization does not increase the enqueue list.** For every two-list queue $q$,
the enqueue list of its normal form is no longer than the enqueue list of $q$. -/
theorem eList_normalize_length_le (q : Std.Queue α) :
    (normalize q).eList.length ≤ q.eList.length := by
  cases q with
  | mk eList dList =>
      cases dList with
      | nil => simp [normalize]
      | cons head tail => simp [normalize]

/-- **The front element of a queue, if it has one.** The peek operation normalizes a
two-list queue $q$ and returns the head of the resulting dequeue list, or no value when
that list is empty. -/
def peek? (q : Std.Queue α) : Option α :=
  (normalize q).dList.head?

/-- **Peeking fails exactly on an empty queue.** For every two-list queue $q$, peeking at
$q$ returns no value if and only if the FIFO contents of $q$ are empty. -/
theorem peek?_eq_none_iff (q : Std.Queue α) : peek? q = none ↔ contents q = [] := by
  simp [peek?, List.head?_eq_none_iff, dList_normalize_eq_nil_iff]

/-- **A successful peek returns the first queued element.** If peeking at a two-list queue
$q$ returns $a$, then $a$ is the head of the FIFO contents of $q$. -/
theorem head?_contents_of_peek?_eq_some {q : Std.Queue α} {a : α}
    (h : peek? q = some a) : (contents q).head? = some a := by
  rw [← contents_normalize]
  unfold contents peek? at *
  cases hd : (normalize q).dList with
  | nil => simp [hd] at h
  | cons head tail => simpa [hd] using h

namespace Amortized

/-- **Modeled cost of normalization.** Normalizing a two-list queue $q$ costs the length
of its enqueue list when its dequeue list is empty, since that list is reversed, and costs
zero when the dequeue list is nonempty. -/
def normalizeCost (q : Std.Queue α) : Nat :=
  if q.dList.isEmpty then q.eList.length else 0

/-- **Timed queue normalization.** This operation returns the normal form of a two-list
queue $q$ together with the modeled normalization cost of $q$. -/
def normalize (q : Std.Queue α) : TimeM Nat (Std.Queue α) :=
  ⟨Queue.normalize q, normalizeCost q⟩

@[simp]
theorem normalize_ret (q : Std.Queue α) :
    (normalize q).ret = Queue.normalize q := rfl

@[simp]
theorem normalize_time (q : Std.Queue α) :
    (normalize q).time = normalizeCost q := rfl

/-- **Normalization spends exactly the potential it removes.** For every two-list queue
$q$, the modeled normalization cost plus the potential of the normal form equals the
potential of $q$. -/
theorem normalizeCost_add_potential (q : Std.Queue α) :
    normalizeCost q + potential (Queue.normalize q) = potential q := by
  cases q with
  | mk eList dList =>
      cases dList with
      | nil => simp [normalizeCost, potential, Queue.normalize]
      | cons head tail => simp [normalizeCost, potential, Queue.normalize]

/-- **Dequeueing a normalized queue needs no reversal.** For every two-list queue $q$,
the modeled dequeue cost of its normal form is one when $q$ is nonempty; the statement
below gives the uniform bound of one plus the empty queue's zero-length reversal. -/
theorem dequeueCost_normalize_le (q : Std.Queue α) :
    dequeueCost (Queue.normalize q) ≤ 1 := by
  cases q with
  | mk eList dList =>
      cases dList with
      | nil =>
          cases h : eList.reverse with
          | nil => simp [dequeueCost, Queue.normalize, h]
          | cons head tail => simp [dequeueCost, Queue.normalize, h]
      | cons head tail => simp [dequeueCost, Queue.normalize]

end Amortized

end Cslib.Algorithms.Lean.Queue
