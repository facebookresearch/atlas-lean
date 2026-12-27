/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Adjacent differences classify cyclic relabelings of a nonempty ternary word -/

@[expose] public section
namespace TernaryDifferences

/-- **Record each ternary letter relative to the preceding one.**
`deltas a w` lists, for each letter of `w`, its difference modulo three from the letter
before it, the first letter being compared with `a`. A zero records a repeated letter, not
the literal digit zero.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 9, p. 10, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise defines the substitution that adds one modulo three to every letter; this
difference encoding does not appear in it. -/
def deltas (a : ZMod 3) : List (ZMod 3) → List (ZMod 3)
  | [] => [] | b::w => (b-a)::deltas b w

/-- **Recover a tail word by summing its consecutive differences from a given head.**
Rebuild a word from a starting letter and a list of differences modulo three, by running
sums: `recover a ds` lists the partial sums of `ds` added to `a`.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 9, p. 10, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise defines the substitution that adds one modulo three to every letter; this
decoder does not appear in it. -/
def recover (a : ZMod 3) : List (ZMod 3) → List (ZMod 3)
  | [] => [] | d::ds => (a+d)::recover (a+d) ds

/-- **Consecutive differences classify nonempty ternary words up to a unique global shift.**
Both encoding-decoding orders are identities with a fixed first letter: `recover a` undoes
`deltas a`, and `deltas a` undoes `recover a`. Two words
represented by head and tail have equal difference lists just when adding one constant
modulo three to every letter of the first gives the second. Equality of their heads
after shifting forces that constant, including for one-letter words.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 9, p. 10, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The source defines adding one to all digits modulo three and asks for identities. The two
reconstruction identities, the complete orbit invariant and the unique-shift criterion are
derived here; the exercise does not contain them. -/
theorem classify (a b : ZMod 3) (u v : List (ZMod 3)) :
    recover a (deltas a u)=u ∧ deltas a (recover a u)=u ∧
    (deltas a u=deltas b v ↔ ∃! c : ZMod 3, (a::u).map (fun x => x+c)=b::v) := by
  have dec (x : ZMod 3) (s : List (ZMod 3)) : recover x (deltas x s)=s := by
    induction s generalizing x with | nil => rfl | cons y s ih => simp [deltas,recover,ih]
  have enc (x : ZMod 3) (s : List (ZMod 3)) : deltas x (recover x s)=s := by
    induction s generalizing x with | nil => rfl | cons y s ih => simp [deltas,recover,ih]
  have move (x c : ZMod 3) (s : List (ZMod 3)) :
      deltas (x+c) (s.map (fun y => y+c))=deltas x s := by
    induction s generalizing x with | nil => rfl | cons y s ih => simp [deltas,ih]
  refine ⟨dec _ _,enc _ _,?_,?_⟩
  · intro h; let c := b-a; have head : a+c=b := by dsimp [c]; abel
    have h' := move a c u; rw [head,h] at h'
    have tail := congrArg (recover b) h'; simp only [dec] at tail
    refine ⟨c,by simp [head,tail],?_⟩; intro z hz
    have e : a+z=b := (List.cons.inj hz).1; dsimp [c]; rw [←e]; abel
  · rintro ⟨c,h,_⟩; obtain ⟨rfl,rfl⟩ := List.cons.inj h; exact (move a c u).symm

end TernaryDifferences
