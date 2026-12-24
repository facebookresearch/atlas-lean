/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Tactic

/-! # Centered-tape execution of guarded array blocks -/

@[expose] public section
namespace ArrayBlock

/-- **Instructions following one successful symbol test.**
The symbol is either a bit or blank. A move changes the integer index by one. A jump or an
output transfers control immediately without running the remaining commands in the block.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 13, pp. 33–34,
<https://theory.cs.princeton.edu/complexity/book.pdf>. These constructors represent the
operations of the exercise's array language. -/
inductive Cmd where
  | put (s : Option Bool) | left | right | jump (label : Nat) | output (bit : Bool)
  deriving DecidableEq, Repr

/-- **Execute the source block against an absolutely addressed array.**
The result consists of a next label or output bit, the final index and the whole array.
The default label is used when execution falls off the end of the commands.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 13, pp. 33–34,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This specifies a fall-through
convention for the program of the exercise. -/
def source (next : Nat) : List Cmd → Int → (Int → Option Bool) →
    (Nat ⊕ Bool) × Int × (Int → Option Bool)
  | [],h,A => (.inl next,h,A)
  | .left::xs,h,A => source next xs (h-1) A
  | .right::xs,h,A => source next xs (h+1) A
  | .put s::xs,h,A => source next xs h (Function.update A h s)
  | .jump k::_,h,A => (.inl k,h,A)
  | .output b::_,h,A => (.inr b,h,A)

/-- **Execute one command with a centered tape and a finite program suffix.**
Address zero is the scanned cell. Motion reindexes the tape; a write edits only that cell.
The finite command suffix is control, not a second data tape. A completed block holds its
boundary configuration fixed so the same time budget works for early exits.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 13, pp. 33–34,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the local transition system for
the single-head simulation. -/
def tick (next : Nat) : (List Cmd ⊕ (Nat ⊕ Bool)) × (Int → Option Bool) →
    (List Cmd ⊕ (Nat ⊕ Bool)) × (Int → Option Bool)
  | (.inr q,T) => (.inr q,T)
  | (.inl [],T) => (.inr (.inl next),T)
  | (.inl (.left::xs),T) => (.inl xs,fun i => T (i-1))
  | (.inl (.right::xs),T) => (.inl xs,fun i => T (i+1))
  | (.inl (.put s::xs),T) => (.inl xs,Function.update T 0 s)
  | (.inl (.jump k::_),T) => (.inr (.inl k),T)
  | (.inl (.output b::_),T) => (.inr (.inr b),T)

private theorem block (next : Nat) (xs : List Cmd) (h : Int) (A : Int → Option Bool) :
    let z := source next xs h A
    (tick next)^[xs.length+1] (.inl xs,fun i => A (h+i)) = (.inr z.1,fun i => z.2.2 (z.2.1+i)) := by
  have freeze (q : Nat ⊕ Bool) (T : Int → Option Bool) (n : Nat) :
      (tick next)^[n] (.inr q,T) = (.inr q,T) := by
    induction n with | zero => rfl | succ n ih => simpa [Function.iterate_succ_apply,tick] using ih
  induction xs generalizing h A with
  | nil => simp [source,tick]
  | cons c xs ih =>
    simp only [List.length_cons,Function.iterate_succ_apply]; cases c with
    | jump k => exact freeze _ _ _
    | output b => exact freeze _ _ _
    | left => simpa [tick,source,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using ih (h-1) A
    | right => simpa [tick,source,add_assoc,add_comm,add_left_comm] using ih (h+1) A
    | put s =>
      have eq : Function.update (fun i => A (h+i)) 0 s =
          fun i => Function.update A h s (h+i) := by
        funext i; by_cases e : i=0 <;> simp [e]
      simpa [tick,source,eq] using ih h (Function.update A h s)

/-- **A single symbol dispatch followed by bounded tape steps simulates a guarded line.**
Use the current symbol to choose a block, with the empty block representing a failed guard.
After at most one terminal check in addition to the selected commands, the tape machine
agrees with the source label or output and with its entire array relative to the new head.
Counting the initial dispatch costs one more step. This is a block simulation, not a
formal complexity-class inclusion.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 1 exercises, Exercise 13, pp. 33–34,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise asks for linear overhead.
This verifies the finite-control block simulation on a two-way tape, including branches that
exit before the last command. -/
theorem guarded (next : Nat) (dir : Option Bool → List Cmd) (h : Int) (A : Int → Option Bool) :
    let xs := dir (A h); let z := source next xs h A
    (tick next)^[xs.length+1] (.inl (dir ((fun i => A (h+i)) 0)),fun i => A (h+i)) =
      (.inr z.1,fun i => z.2.2 (z.2.1+i)) := by simpa using block next (dir (A h)) h A

end ArrayBlock
