/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # A flat undo journal for a stack of saved tapes -/

@[expose] public section
namespace SnapshotUndo

/-- **Instructions for tape writes, head motion and nested snapshots.**
The head is a natural position; left motion at zero saturates. A save pushes the entire
current tape but not its head. A restore keeps the current head and fails on underflow.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 13, p. 20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
specifies tape saves and restores. The motion convention is fixed here. -/
inductive Op (A : Type*) where
  | write (v : A) | right | left | save | restore
  deriving Repr, DecidableEq

/-- **Rewind the most recent group of writes.**
A journal entry is either a save marker or an address and its previous value. Read from
newest to oldest, installing each previous value. At the first marker return the restored
tape and the unconsumed journal; reaching the end without a marker is a failed restore.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 13, p. 20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This rollback
algorithm implements the snapshot semantics defined in the exercise. -/
def rewind {A : Type*} : List (Option (Nat × A)) → (Nat → A) →
    Option ((Nat → A) × List (Option (Nat × A)))
  | [],_ => none
  | none::j,t => some (t,j)
  | some (i,a)::j,t => rewind j (Function.update t i a)

/-- **One machine step with a flat journal instead of whole saved tapes.**
A configuration holds the current head, tape and journal. On every write push its address
and old value. On a save push only a marker. A restore consumes one marked group and keeps
the head fixed. Even repeated writes to the same cell are replayed in reverse order.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 13, p. 20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The journal
representation and its operations are constructed here. -/
def step {A : Type*} (op : Op A) (x : Nat × (Nat → A) × List (Option (Nat × A))) :
    Option (Nat × (Nat → A) × List (Option (Nat × A))) := match op with
  | .left => some (x.1-1,x.2)
  | .right => some (x.1+1,x.2)
  | .write a => some (x.1,Function.update x.2.1 x.1 a,some (x.1,x.2.1 x.1)::x.2.2)
  | .save => some (x.1,x.2.1,none::x.2.2)
  | .restore => (rewind x.2.2 x.2.1).map fun (t,j) => (x.1,t,j)

/-- **Whole-tape reference semantics.**
Keep a list of full snapshots rather than a journal. Pushing saves the current tape;
popping restores the saved contents, leaves the head as it is now, and fails if the stack
is empty. The other instructions change only the current tape or head.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 13, p. 20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This directly
models the stack of tapes described by the exercise. -/
def reference {A : Type*} (op : Op A) (x : Nat × (Nat → A) × List (Nat → A)) :
    Option (Nat × (Nat → A) × List (Nat → A)) := match op with
  | .left => some (x.1-1,x.2)
  | .right => some (x.1+1,x.2)
  | .write a => some (x.1,Function.update x.2.1 x.1 a,x.2.2)
  | .save => some (x.1,x.2.1,x.2.1::x.2.2)
  | .restore => match x.2.2 with | [] => none | t::s => some (x.1,t,s)

private def stack {A : Type*} : List (Option (Nat × A)) → (Nat → A) → List (Nat → A)
  | [],_ => []
  | none::j,t => t :: stack j t
  | some (i,a)::j,t => stack j (Function.update t i a)

private theorem undoes {A : Type*} (h : Nat) (j : List (Option (Nat × A))) (t : Nat → A) :
    ((rewind j t).map fun (u,k) => (h,u,stack k u)) =
      (match stack j t with | [] => none | u::s => some (h,u,s)) := by
  induction j generalizing t with
  | nil => rfl
  | cons o j ih => cases o with
    | none => rfl
    | some p => exact ih _

/-- **Every finite command trace refines a literal stack of tapes.**
From arbitrary head and tape and no saved versions, execute any list of commands. Both
machines fail on exactly the same traces. On success they agree on the head and all tape
cells, even when intermediate restores follow head moves or writes at several save depths.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 13, p. 20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This proves trace
equivalence for the local representation, not an encoded single-tape complexity bound. -/
theorem equivalence {A : Type*} (ops : List (Op A)) (i : Nat) (t : Nat → A) :
    ((ops.foldlM (fun x op => step op x) (i,t,[])).map fun x => (x.1,x.2.1)) =
      ((ops.foldlM (fun x op => reference op x) (i,t,[])).map fun x => (x.1,x.2.1)) := by
  let decode := fun (x : Nat × (Nat → A) × List (Option (Nat × A))) =>
    (x.1,x.2.1,stack x.2.2 x.2.1)
  have one (op : Op A) (x) : (step op x).map decode = reference op (decode x) := by
    obtain ⟨h,u,j⟩ := x; cases op with
    | left | right | save => rfl
    | write a => simp [decode,step,reference,stack,Function.update_idem,Function.update_eq_self]
    | restore => simpa [decode,step,reference,Option.map_map,Function.comp_def] using undoes h j u
  have many (os : List (Op A)) (x) :
      (os.foldlM (fun s op => step op s) x).map decode =
        os.foldlM (fun s op => reference op s) (decode x) := by
    induction os generalizing x with
    | nil => rfl
    | cons o os ih => simp only [List.foldlM_cons,←one]; cases e : step o x with
      | none => rfl
      | some s => exact ih s
  have eq := congrArg (Option.map (fun x : Nat × (Nat → A) × List (Nat → A) => (x.1,x.2.1)))
    (many ops (i,t,[]))
  simpa only [Option.map_map,Function.comp_def,decode,stack] using eq

end SnapshotUndo
