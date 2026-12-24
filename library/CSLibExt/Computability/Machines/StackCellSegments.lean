/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-!
# Delimited segments for a list zipper of stacks

A list zipper of stacks (stacks left of the current one, the current stack, stacks to its right)
is represented by a pair of delimited symbol lists under four list operations. This does not
state the simulation of a stack-tape machine by a standard Turing machine asked for in Erickson,
Lecture 6, Exercise 12.
-/

@[expose] public section
namespace StackCells

/-- **Encode a sequence of stacks by delimiter-terminated segments.**
Inside each segment the first symbol is the top. An empty segment consists of its delimiter
alone; absence of a further segment denotes infinitely many empty cells. Delimiters are not
stack letters, even when the symbol alphabet already contains a blank of its own.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 12, p. 20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
concerns independent stacks; this delimited encoding of a list of stacks is defined here. -/
def encode {A : Type*} (cells : List (List A)) : List (Option A) :=
  cells.flatMap fun s => s.map some ++ [none]

private def split {A : Type*} : List (Option A) → List A × List (Option A)
  | [] => ([],[])
  | none::r => ([],r)
  | some a::r => let z := split r; (a::z.1,z.2)

private theorem split_ok {A} (s : List A) (r : List (Option A)) :
    split (s.map some ++ none::r) = (s,r) := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [split,ih]

/-- **Command on a list zipper of stacks.**
In addition to motion left or right, push a letter or pop the current stack. Popping an
empty stack does nothing. At the left boundary a left move leaves the position fixed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 12, p. 20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The push, pop and
empty-stack behavior follow the problem's specification. -/
inductive Cmd (A : Type*) where
  | push (a : A) | pop | left | right
  deriving DecidableEq, Repr

/-- **One step on the reference cells.**
Represent the cells left of the current one in nearest-first order, then the current stack and a
right list in increasing order. Omitted cells to the right are empty. The position may move
outward onto fresh empty stacks without any preset length.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 12, p. 20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This models the
exercise's per-cell stacks, with a left boundary at which a left move stays put. -/
def reference {A : Type*} (c : Cmd A) (x : List (List A) × List A × List (List A)) :
    List (List A) × List A × List (List A) := match c with
  | .push a => (x.1,a::x.2.1,x.2.2)
  | .pop => (x.1,x.2.1.tail,x.2.2)
  | .left => match x.1 with | [] => x | s::l => (l,s,x.2.1::x.2.2)
  | .right => (x.2.1::x.1,x.2.2.headD [],x.2.2.tail)

/-- **Command on a pair of delimited symbol lists.**
The forward list begins with the current segment. Pushing prepends a letter; popping removes
the front symbol only if it is not a delimiter. A move splits a list at its first delimiter and
moves that whole segment to the front of the other list. Moving right past the end of the
forward list leaves a single new empty segment. These are list operations, not single-cell
steps of a standard Turing machine.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 12, p. 20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. These list
operations are defined here. -/
@[no_expose] def step {A : Type*} (c : Cmd A) (x : List (Option A) × List (Option A)) :
    List (Option A) × List (Option A) := match c with
  | .push a => (x.1,some a::x.2)
  | .pop => match x.2 with | some _::r => (x.1,r) | _ => x
  | .left => match x.1 with | [] => x | _::_ => let (s,l) := split x.1; (l,s.map some ++ none::x.2)
  | .right => let (s,r) := split x.2; (s.map some ++ none::x.1,if r.isEmpty then [none] else r)

private def repr {A} (x : List (List A) × List A × List (List A)) :=
  (encode x.1,encode (x.2.1::x.2.2))
private theorem cons_enc {A} (s : List A) (r : List (List A)) :
    encode (s::r) = s.map some ++ none :: encode r := by simp [encode,List.append_assoc]
private theorem one {A} (c : Cmd A) (x : List (List A) × List A × List (List A)) :
    step c (repr x) = repr (reference c x) := by
  obtain ⟨ls,s,rs⟩ := x; cases c with
  | push a => simp [step,reference,repr,cons_enc]
  | pop => cases s <;> simp [step,reference,repr,cons_enc]
  | left => cases ls with
    | nil => rfl
    | cons u l =>
      cases u <;> simp [step,reference,repr,cons_enc,split,split_ok]
  | right => cases rs with
    | nil => simp [step,reference,repr,split_ok,encode]
    | cons u r => cases u <;> simp [step,reference,repr,cons_enc,split_ok]

/-- **Delimited lists represent a list zipper of stacks under a fixed command list.**
For a reference configuration $(l,s,r)$, the front symbol of the encoding of $s::r$ is the top
of $s$ (or none when $s$ is empty). For any fixed list of commands, folding `step` from the pair
of encodings of $l$ and $s::r$ gives exactly the pair of encodings of the result of folding
`reference` from $(l,s,r)$. This does not state a simulation by a standard Turing machine.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 12, p. 20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for
a simulation by a standard Turing machine; this representation lemma is proved here. -/
theorem simulation {A : Type*} (cs : List (Cmd A)) (l : List (List A)) (s : List A)
    (r : List (List A)) :
    ((encode (s::r)).head?).join = s.head? ∧
    cs.foldl (fun x c => step c x) (encode l,encode (s::r)) =
      let z := cs.foldl (fun x c => reference c x) (l,s,r); (encode z.1,encode (z.2.1::z.2.2)) := by
  constructor
  · cases s <;> simp [cons_enc]
  · have run (ds : List (Cmd A)) (x) : ds.foldl (fun y c => step c y) (repr x) =
        repr (ds.foldl (fun y c => reference c y) x) := by
      induction ds generalizing x with
      | nil => rfl
      | cons c ds ih => rw [List.foldl_cons,List.foldl_cons,one,ih]
    exact run cs (l,s,r)

end StackCells
