/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.InfiniteWord.SquareFreeWord

/-! # Short square factors in binary words -/

public section

namespace MetaMathlibExt

/-- **Four binary letters force a short square.** A binary word of length at least four
contains either a doubled letter or four alternating letters as a contiguous factor.

Source: Jeff Erickson, *Models of Computation*, Spring 2018 (December 28, 2018), Lecture 3,
Exercise 4(o), printed p. 23 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
This short-witness bound is derived here to answer the exercise's regularity question. -/
theorem exists_short_square_infix_bool {w : List Bool} (hw : 4 ≤ w.length) :
    ∃ a : Bool, [a, a] <:+: w ∨ [a, !a, a, !a] <:+: w := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> simp at hw
  have four : ∀ a b c d : Bool, ∃ e : Bool,
      [e, e] <:+: [a, b, c, d] ∨ [e, !e, e, !e] <:+: [a, b, c, d] := by decide
  obtain ⟨e, he | he⟩ := four a b c d
  · exact ⟨e, Or.inl (List.infix_append_of_infix_left (l₃ := t) he)⟩
  · exact ⟨e, Or.inr (List.infix_append_of_infix_left (l₃ := t) he)⟩

/-- **The seven square-free binary words.** Besides the empty word there are the two
single letters, the two pairs of unequal letters, and the two alternating triples.

Source: Jeff Erickson, *Models of Computation*, Spring 2018 (December 28, 2018), Lecture 3,
Exercise 4(o), printed p. 23 (PDF p. 58),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise concerns an interior repetition; this classification is a derived binary result. -/
theorem isSquareFreeWord_bool_iff (w : List Bool) :
    IsSquareFreeWord w ↔ w ∈ [[], [false], [true], [false, true], [true, false],
      [false, true, false], [true, false, true]] := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  · rw [isSquareFreeWord_iff_inits_tails]; decide
  · rw [isSquareFreeWord_iff_inits_tails]; revert a; decide
  · rw [isSquareFreeWord_iff_inits_tails]; revert a b; decide
  · rw [isSquareFreeWord_iff_inits_tails]; revert a b c; decide
  · constructor
    · intro h
      obtain ⟨e, he | he⟩ := exists_short_square_infix_bool (w := a :: b :: c :: d :: t) (by simp)
      · exact (h _ he ⟨[e], by simp, rfl⟩).elim
      · exact (h _ he ⟨[e, !e], by simp, rfl⟩).elim
    · simp

end MetaMathlibExt
