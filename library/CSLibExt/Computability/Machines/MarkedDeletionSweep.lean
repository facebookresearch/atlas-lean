/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # A marked-hole deletion sweep -/

@[expose] public section
namespace DeletionSweep

/-- **Cursor phases of the marked deletion algorithm.**
The unchanged left prefix is outside the work segment. Within that segment the first cell
is marked as the return point. The machine scans right of a hole, carries a letter left,
writes it back, then advances to the next hole. A reversed list records completed letters
left of the current hole; rewind moves those letters back to the forward side.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.6, Insertion and Deletion, p. 11,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. These phases
implement the lecture's marked shift for deleting a cell. -/
inductive State (A : Type*) where
  | mark (deleted : A) (rest : List A)
  | inspect (doneRev rest : List A)
  | carry (doneRev : List A) (a : A) (rest : List A)
  | advance (doneRev rest : List A)
  | rewind (left right : List A)
  | stop (output : List A)
  deriving Repr, DecidableEq

/-- **One action in the finite work segment.**
Marking forgets the target letter and moves right. Inspecting a letter picks it up and
moves back to the hole; carrying writes it and moves right; advancing moves right once
more to inspect the next source. At the end marker erase the last stale copy, then rewind
to the original mark. The stopped state leaves the final tape unchanged.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.6, Insertion and Deletion, p. 11,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The concrete cursor
protocol and its timing convention are specified here. -/
def tick {A : Type*} : State A → State A
  | .mark _ xs => .inspect [] xs
  | .inspect l (a::r) => .carry l a r
  | .carry l a r => .advance (a::l) r
  | .advance l r => .inspect l r
  | .inspect l [] => .rewind l []
  | .rewind (a::l) r => .rewind l (a::r)
  | .rewind [] r => .stop r
  | .stop r => .stop r

/-- **Head offset relative to the original marked cell.**
The first unshifted source is one cell farther right than the corresponding hole. On a
carry step the head is on the hole itself; during rewind it is one past the reversed
prefix. A stopped machine is back at offset zero.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.6, Insertion and Deletion, p. 11,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This reports the
head locations of the local implementation. -/
def head {A : Type*} : State A → Nat
  | .mark _ _ | .stop _ => 0
  | .inspect l _ => l.length+1
  | .carry l _ _ | .advance l _ | .rewind l _ => l.length

private def run {A : Type*} : Nat → State A → State A
  | 0,s => s
  | n+1,s => run n (tick s)

private theorem back {A} (l r : List A) :
    run (l.length+1) (.rewind l r) = .stop (l.reverse++r) := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih => simpa [run,tick,List.append_assoc] using ih (a::r)

private theorem sweep {A} (l r : List A) :
    run (4*r.length+l.length+2) (.inspect l r) = .stop (l.reverse++r) := by
  induction r generalizing l with
  | nil => simpa [run,tick] using back l []
  | cons a r ih =>
    have e : 4*(a::r).length+l.length+2 = (4*r.length+(a::l).length+2)+3 := by simp; omega
    rw [e]
    simpa only [run,tick,List.reverse_cons,List.append_assoc,List.singleton_append] using ih (a::l)

/-- **Deleting at any marked position returns exactly the prefix and the shifted tail.**
Given an arbitrary left prefix, a target letter and a suffix of length $m$, the protocol
reaches the marked position with the suffix occupying the former target cell after $4m+3$
local actions. The prefix never changes. A target at the last occupied cell has empty
suffix and uses three actions. One tick here is a phase action, not a claimed optimal cost.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.6, Insertion and Deletion, p. 11,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text sketches
the marked deletion sweep; the final head and clock are proved here. -/
theorem deletion {A : Type*} (l : List A) (a : A) (r : List A) :
    let last := (List.range (4*r.length+3)).foldl (fun s _ => tick s) (.mark a r)
    last = .stop r ∧ l ++ (match last with | .stop out => out | _ => []) = l++r ∧
      head last = 0 := by
  intro last; have rounds (ns : List Nat) (s : State A) : ns.foldl (fun z _ => tick z) s =
      run ns.length s := by
    induction ns generalizing s with
    | nil => rfl
    | cons _ ns ih => exact ih _
  have e : last = .stop r := by
    dsimp [last]; rw [rounds,List.length_range]; simpa [run,tick] using sweep ([] : List A) r
  simp [e,head]

end DeletionSweep
