/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.DA.EncodedDFA

/-!
# Regular intersection emptiness

For a fixed filter language `P`, the positive inputs are the encoded deterministic finite
automata whose accepted language meets `P`. This is also called regular realizability.
The filter is a language of words, not a language of automaton encodings. The problem is
not asserted to be decidable for arbitrary filters; if the positive words are supplied as
a finite list, each can be tested by running the automaton.

Source: Petra Wolf, *From decidability to undecidability by considering regular sets of
instances*, Theoretical Computer Science 899 (2022), 25–38,
[arXiv:1906.08027v2](https://arxiv.org/abs/1906.08027v2), Definition 1.
-/

@[expose] public section

namespace Cslib.Automata

variable {α : Type*} [DecidableEq α]

/-- The regular intersection emptiness problem with filter `P`: an encoded DFA is a positive
instance if it accepts at least one word of `P`. -/
def regularIntersectionEmptiness (P : Language α) : Set (EncodedDFA α) :=
  {D | ∃ w, w ∈ D.language ∧ w ∈ P}

/-- An encoded DFA is a positive instance of regular intersection emptiness with filter `P`
exactly when its language and `P` have nonempty intersection. -/
theorem mem_regularIntersectionEmptiness_iff {P : Language α} {D : EncodedDFA α} :
    D ∈ regularIntersectionEmptiness P ↔
      (Set.Nonempty : Set (List α) → Prop) (D.language ⊓ P) :=
  Iff.rfl

/-- Changing the automaton representation without changing its language preserves the answer. -/
theorem regularIntersectionEmptiness_congr {P : Language α} {D E : EncodedDFA α}
    (h : D.language = E.language) :
    D ∈ regularIntersectionEmptiness P ↔ E ∈ regularIntersectionEmptiness P := by
  simp only [mem_regularIntersectionEmptiness_iff, h]

/-- Enlarging the filter can only add positive instances. -/
theorem regularIntersectionEmptiness_mono {P Q : Language α} (h : P ≤ Q) :
    regularIntersectionEmptiness P ⊆ regularIntersectionEmptiness Q := by
  rintro D ⟨w, hw, hp⟩
  exact ⟨w, hw, h hp⟩

/-- Hitting a union of filters is equivalent to hitting at least one constituent filter. -/
theorem regularIntersectionEmptiness_union (P Q : Language α) :
    regularIntersectionEmptiness (P + Q) =
      regularIntersectionEmptiness P ∪ regularIntersectionEmptiness Q := by
  ext D
  constructor
  · rintro ⟨w, hD, hp | hq⟩
    · exact Or.inl ⟨w, hD, hp⟩
    · exact Or.inr ⟨w, hD, hq⟩
  · rintro (⟨w, hD, hp⟩ | ⟨w, hD, hq⟩)
    · exact ⟨w, hD, Or.inl hp⟩
    · exact ⟨w, hD, Or.inr hq⟩

/-- Decide regular intersection emptiness when the filter is supplied as a finite list of
positive words. Duplicates have no effect. -/
def regularIntersectionFinite (positives : List (List α)) (D : EncodedDFA α) : Bool :=
  positives.any fun w => decide (w ∈ D.language)

/-- The finite-list search returns true exactly on the positive inputs for its listed filter. -/
theorem regularIntersectionFinite_eq_true_iff (positives : List (List α)) (D : EncodedDFA α) :
    regularIntersectionFinite positives D = true ↔
      D ∈ regularIntersectionEmptiness {w | w ∈ positives} := by
  simp only [regularIntersectionFinite, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨w, hp, hD⟩
    exact ⟨w, hD, hp⟩
  · rintro ⟨w, hD, hp⟩
    exact ⟨w, hp, hD⟩

end Cslib.Automata
