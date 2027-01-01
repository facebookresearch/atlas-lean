/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Counting pattern matches across a concatenation -/

@[expose] public section
namespace FactorCuts

/-- **Count all starting positions of a nonempty factor.**
For each position before the end of the text, count one if the pattern is a prefix of the
remaining text. A successful match advances just one letter, so overlaps are retained.
For an empty pattern this convention omits the position beyond the last letter.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 3, p. 8, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
This occurrence counter refines the exercise's factor-membership question. -/
def count {A : Type*} [DecidableEq A] (p : List A) : List A → Nat
  | [] => 0
  | a::w => (if p <+: a::w then 1 else 0) + count p w

/-- **Count the strictly crossing matches at a specified cut.**
Try each nonempty suffix of the left word exactly once. If that suffix is shorter than the
pattern and equals its initial segment, test the remaining pattern against the right word.
Neither a match ending at the cut nor one beginning there is counted.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 3, p. 8, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The suffix-prefix split in the exercise is restricted to strict crossings here. -/
def crossing {A : Type*} [DecidableEq A] (p : List A) : List A → List A → Nat
  | [],_ => 0
  | a::x,y =>
    let k := x.length+1
    (if k < p.length ∧ p.take k = a::x ∧ p.drop k <+: y then 1 else 0) + crossing p x y

private theorem splits {A : Type*} (p x y : List A) (h : x.length < p.length) :
    p <+: x++y ↔ p.take x.length = x ∧ p.drop x.length <+: y := by
  constructor
  · rintro ⟨z,e⟩
    have a := congrArg (List.take x.length) e
    have b := congrArg (List.drop x.length) e
    exact ⟨by simpa [List.take_append_of_le_length h.le] using a,
      ⟨z,by simpa [List.drop_append_of_le_length h.le] using b⟩⟩
  · rintro ⟨s,⟨z,hz⟩⟩; refine ⟨z,?_⟩
    rw [←s,←hz,←List.append_assoc,List.take_append_drop]

private theorem short {A} (p x y : List A) (h : p.length ≤ x.length) :
    p <+: x++y ↔ p <+: x := by
  constructor
  · intro hp; exact List.prefix_of_prefix_length_le hp (List.prefix_append _ _) h
  · intro hp; exact hp.trans (List.prefix_append _ _)

/-- **The occurrence count splits into left, right and strictly crossing starts.**
For a pattern over a decidable alphabet, the count on $xy$ is the sum of its two
internal counts and the number of compatible splits at their join. The crossing count is
at most $\min(|x|, |p|-1)$, with truncated subtraction. For an empty pattern the crossing count
is zero.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 3, p. 8, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The source asks for three possibly overlapping conditions for membership. The disjoint count
and bound are derived here. -/
theorem split_count {A : Type*} [DecidableEq A] (p x y : List A) :
    count p (x++y) = count p x + count p y + crossing p x y ∧
    crossing p x y ≤ min x.length (p.length-1) := by
  induction x with
  | nil => simp [count,crossing]
  | cons a x ih =>
    obtain ⟨eq,bound⟩ := ih
    by_cases h : (a::x).length < p.length
    · have no : ¬p <+: a::x := fun pre => (by have := pre.length_le; omega)
      have e := splits p (a::x) y h
      simp only [List.cons_append,List.length_cons] at h e ⊢
      simp only [count,crossing,no,ite_false,h,true_and,eq,←e]; split_ifs <;> omega
    · have e := short p (a::x) y (by omega)
      simp only [List.cons_append,List.length_cons] at h e ⊢
      simp only [count,crossing,h,false_and,ite_false,eq,e]; split_ifs <;> omega

end FactorCuts
