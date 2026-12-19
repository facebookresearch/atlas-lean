/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.RegularQuotient
import Cslib.Computability.Languages.RegularLanguage

/-!
# Extremal words for the prefix, suffix and factor orders

Here a factor is contiguous. A proper factor leaves a nonempty word on at least one side.
-/

public section

namespace Cslib.Language

variable {α : Type*} {L : Language α}

private theorem regular_nonempty_words : Language.IsRegular {u : List α | u ≠ []} :=
  (IsRegular.one (Symbol := α)).compl

private theorem regular_inside (A B : Language α) (h : L.IsRegular) :
    Language.IsRegular {w : List α | ∃ u ∈ A, ∃ v ∈ B, u ++ w ++ v ∈ L} := by
  exact IsRegular.leftQuotientSet (IsRegular.rightQuotientSet h B) A

private theorem regular_outside {A B : Language α} (a : A.IsRegular) (h : L.IsRegular)
    (b : B.IsRegular) : Language.IsRegular {w : List α | ∃ u ∈ A, ∃ x ∈ L, ∃ v ∈ B,
      u ++ x ++ v = w} := by
  refine (congrArg Language.IsRegular ?_).mpr (IsRegular.mul (IsRegular.mul a h) b)
  ext w
  simp only [Language.mem_mul]
  constructor
  · rintro ⟨u, hu, x, hx, v, hv, rfl⟩
    exact ⟨u ++ x, ⟨u, hu, x, hx, rfl⟩, v, hv, rfl⟩
  · rintro ⟨_, ⟨u, hu, x, hx, rfl⟩, v, hv, rfl⟩
    exact ⟨u, hu, x, hx, v, hv, rfl⟩

/-- If $L$ and $B$ are regular languages, and a property $P$ of words holds exactly at the words
outside $B$, then the words of $L$ satisfying $P$ form a regular language. -/
private theorem regular_of_iff_not_mem (h : L.IsRegular) {B : Language α} (hB : B.IsRegular)
    {P : List α → Prop} (hP : ∀ w, P w ↔ w ∉ B) :
    Language.IsRegular {w : List α | w ∈ L ∧ P w} := by
  refine (congrArg Language.IsRegular ?_).mpr (h.inf hB.compl)
  ext w
  exact and_congr_right' (hP w)

/-- **Prefix-maximal words.** The words in a regular language $L$ admitting no nonempty
right extension in $L$ form a regular language.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 6(j), p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for regularity of prefix-maximal words over a finite alphabet. The
arbitrary-alphabet statement is proved here. -/
theorem IsRegular.prefix_maximal_words (h : L.IsRegular) :
    Language.IsRegular {w : List α | w ∈ L ∧ ∀ v, w ++ v ∈ L → v = []} := by
  refine regular_of_iff_not_mem h (IsRegular.rightQuotientSet h {v | v ≠ []}) fun w => ?_
  change _ ↔ ¬ ∃ v : List α, v ≠ [] ∧ w ++ v ∈ L
  grind

/-- **Suffix-minimal words.** The words in a regular language $L$ with no proper suffix
in $L$ form a regular language.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 6(k), p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for regularity of suffix-minimal words over a finite alphabet. The
arbitrary-alphabet statement is proved here. -/
theorem IsRegular.suffix_minimal_words (h : L.IsRegular) :
    Language.IsRegular {w : List α | w ∈ L ∧ ∀ u v, u ++ v = w → v ∈ L → u = []} := by
  refine regular_of_iff_not_mem h (IsRegular.mul regular_nonempty_words h) fun w => ?_
  change _ ↔ ¬ ∃ u : List α, u ≠ [] ∧ ∃ v ∈ L, u ++ v = w
  grind

/-- **Factor-minimal words.** The words of a regular language $L$ having no proper
contiguous factor in $L$ form a regular language.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 6(l), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for regularity of words minimal for contiguous factors over a finite alphabet.
The arbitrary-alphabet statement is proved here. -/
theorem IsRegular.factor_minimal_words (h : L.IsRegular) :
    Language.IsRegular {w : List α | w ∈ L ∧
      ∀ u x v, u ++ x ++ v = w → x ∈ L → u = [] ∧ v = []} := by
  have left := regular_outside (regular_nonempty_words (α := α)) h IsRegular.top
  have right := regular_outside IsRegular.top h (regular_nonempty_words (α := α))
  refine regular_of_iff_not_mem h (left.add right) fun w => ?_
  change _ ↔ ¬ ((∃ u : List α, u ≠ [] ∧ ∃ x ∈ L, ∃ v ∈ (Set.univ : Set (List α)),
    u ++ x ++ v = w) ∨
    (∃ u ∈ (Set.univ : Set (List α)), ∃ x ∈ L, ∃ v : List α, v ≠ [] ∧ u ++ x ++ v = w))
  simp only [Set.mem_univ, true_and]
  grind

/-- **Factor-maximal words.** The words of a regular language $L$ that are not proper
contiguous factors of any other word of $L$ form a regular language.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 6(m), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for regularity of words maximal for contiguous factors over a finite alphabet.
The arbitrary-alphabet statement is proved here. -/
theorem IsRegular.factor_maximal_words (h : L.IsRegular) :
    Language.IsRegular {w : List α | w ∈ L ∧ ∀ u v, u ++ w ++ v ∈ L → u = [] ∧ v = []} := by
  have left := regular_inside ({u | u ≠ []} : Language α) ⊤ h
  have right := regular_inside ⊤ ({v | v ≠ []} : Language α) h
  refine regular_of_iff_not_mem h (left.add right) fun w => ?_
  change _ ↔ ¬ ((∃ u : List α, u ≠ [] ∧ ∃ v ∈ (Set.univ : Set (List α)), u ++ w ++ v ∈ L) ∨
    (∃ u ∈ (Set.univ : Set (List α)), ∃ v : List α, v ≠ [] ∧ u ++ w ++ v ∈ L))
  simp only [Set.mem_univ, true_and]
  grind

end Cslib.Language
