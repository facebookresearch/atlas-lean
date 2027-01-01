/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.LTL.FinitePrefix
public import CSLibExt.Probability.WordCylinders
import Cslib.Foundations.Data.OmegaSequence.Init

/-!
# Good and bad prefixes of infinite words

The continuations of a finite word form a cylinder. Containment in a language and
disjointness from it describe the two definite verdicts. For a language defined by an
LTL formula these agree with the satisfied and violated cases of `prefixVerdict`.
-/

@[expose] public section

namespace Cslib

open Automata.WordProbability

variable {α : Type*}

/-- Viewing functions as ω-sequences takes the cylinder of `u` to exactly the words
obtained by concatenating `u` with an arbitrary infinite word. -/
theorem Automata.WordProbability.image_wordCylinder_eq_range (u : List α) :
    ωSequence.mk '' wordCylinder u = Set.range (fun w : ωSequence α => u ++ω w) := by
  ext w
  constructor
  · rintro ⟨f, hf, rfl⟩
    simp only [wordCylinder, Set.mem_iInter, Set.mem_ofPred_eq] at hf
    have h : (ωSequence.mk f).take u.length = u := by
      apply List.ext_getElem (by simp)
      intro i hi hi'
      rw [ωSequence.take_get]
      exact hf ⟨i, hi'⟩
    refine ⟨(ωSequence.mk f).drop u.length, ?_⟩
    simpa only [h] using ωSequence.append_take_drop u.length (ωSequence.mk f)
  · rintro ⟨v, rfl⟩
    refine ⟨(u ++ω v).get, ?_, rfl⟩
    simp only [wordCylinder, Set.mem_iInter, Set.mem_ofPred_eq]
    exact fun i => ωSequence.get_append_left i.val u v i.isLt

namespace ωLanguage

variable (L : ωLanguage α) (u : List α)

/-- A finite word, possibly empty, is a good prefix for `L` if the entire cylinder
of its infinite extensions lies in `L`. The second reference uses sets of atoms as letters.

Source: [O. Kupferman and M. Y. Vardi, *Model checking of safety properties*
(author copy, §2.2, p. 6)][kupferman2001safety] (not read; unverified).

Source: [A. Bauer, M. Leucker and C. Schallhart, *Runtime verification for LTL and TLTL*
(author copy, §3.1, Definition 3.1, p. 19)][bauer2011runtime] (not read; unverified). -/
def IsGoodPrefix : Prop :=
  ωSequence.mk '' wordCylinder u ⊆ L.toSet

/-- A finite word, possibly empty, is a bad prefix for `L` if the cylinder of its infinite
extensions has empty intersection with `L`. The second reference uses sets of atoms as letters.

Source: [O. Kupferman and M. Y. Vardi, *Model checking of safety properties*
(author copy, §2.2, p. 6)][kupferman2001safety] (not read; unverified).

Source: [A. Bauer, M. Leucker and C. Schallhart, *Runtime verification for LTL and TLTL*
(author copy, §3.1, Definition 3.1, p. 19)][bauer2011runtime] (not read; unverified). -/
def IsBadPrefix : Prop :=
  (ωSequence.mk '' wordCylinder u) ∩ L.toSet = ∅

/-- A prefix is good exactly when every infinite continuation gives a word in `L`. -/
theorem isGoodPrefix_iff : L.IsGoodPrefix u ↔ ∀ w : ωSequence α, u ++ω w ∈ L := by
  rw [IsGoodPrefix, image_wordCylinder_eq_range, Set.range_subset_iff]
  rfl

/-- A prefix is bad exactly when every infinite continuation gives a word outside `L`. -/
theorem isBadPrefix_iff : L.IsBadPrefix u ↔ ∀ w : ωSequence α, u ++ω w ∉ L := by
  rw [IsBadPrefix, image_wordCylinder_eq_range, ← Set.disjoint_iff_inter_eq_empty,
    Set.disjoint_left]
  exact ⟨fun h w => h ⟨w, rfl⟩, fun h _ ⟨w, hw⟩ => hw ▸ h w⟩

/-- A prefix is non-bad exactly when some infinite continuation gives a word in `L`. -/
theorem not_isBadPrefix_iff : ¬ L.IsBadPrefix u ↔ ∃ w : ωSequence α, u ++ω w ∈ L := by
  rw [isBadPrefix_iff, not_forall_not]

/-- Good prefixes for `L` are precisely the bad prefixes for its complement.
This is `Set.sdiff_eq_empty` applied to the cylinder image `ωSequence.mk '' wordCylinder u`
and `L.toSet`, with the equivalence reversed by `Iff.symm`. -/
theorem isGoodPrefix_iff_isBadPrefix_compl : L.IsGoodPrefix u ↔ Lᶜ.IsBadPrefix u :=
  (Set.sdiff_eq_empty (s := ωSequence.mk '' wordCylinder u) (t := L.toSet)).symm

/-- On a nonempty alphabet a good prefix cannot be bad. -/
theorem IsGoodPrefix.not_isBadPrefix [Nonempty α] {L : ωLanguage α} {u : List α}
    (h : L.IsGoodPrefix u) : ¬ L.IsBadPrefix u := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact (not_isBadPrefix_iff L u).mpr ⟨ωSequence.const a, (isGoodPrefix_iff L u).mp h _⟩

/-- The empty prefix is good exactly for the universal language. -/
@[simp] theorem isGoodPrefix_nil_iff : L.IsGoodPrefix [] ↔ L = ⊤ := by
  rw [isGoodPrefix_iff]
  exact ⟨fun h => mem_ext fun w => iff_of_true (h w) (mem_top w), by rintro rfl w; simp⟩

/-- The empty prefix is bad exactly for the empty language. -/
@[simp] theorem isBadPrefix_nil_iff : L.IsBadPrefix [] ↔ L = ⊥ := by
  rw [isBadPrefix_iff]
  exact ⟨fun h => mem_ext fun w => iff_of_false (h w) (notMem_bot w), by rintro rfl w; simp⟩

end ωLanguage

namespace LTL.Word

variable {Atom : Type*} [Nonempty α] (valuation : α → Atom → Prop) (u : List α) (φ : Formula Atom)

/-- A finite prefix gets the satisfied LTL verdict exactly when it is good for the
formula's language over the given nonempty alphabet. -/
theorem prefixVerdict_eq_satisfied_iff_isGoodPrefix :
    prefixVerdict valuation u φ = .satisfied ↔ (language valuation φ).IsGoodPrefix u := by
  rw [prefixVerdict_eq_satisfied_iff, ωLanguage.isGoodPrefix_iff]
  simp only [mem_language]

/-- A finite prefix gets the violated LTL verdict exactly when it is bad for the
formula's language over the given nonempty alphabet. -/
theorem prefixVerdict_eq_violated_iff_isBadPrefix :
    prefixVerdict valuation u φ = .violated ↔ (language valuation φ).IsBadPrefix u := by
  rw [prefixVerdict_eq_violated_iff, ωLanguage.isBadPrefix_iff]
  simp only [mem_language]

end LTL.Word

end Cslib
