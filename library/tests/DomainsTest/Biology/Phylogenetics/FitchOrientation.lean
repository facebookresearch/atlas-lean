/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.FitchOrientation

/-!
# Tests for separating sets and Fitch orientations
-/

namespace DomainsTest.Biology.Phylogenetics.FitchOrientation

open Domains.Biology.Phylogenetics.FitchOrientation
open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)

-- In a three-leaf star, separating leaf 2 colours even the root, but with the other block.
private def star : Finset (Finset ℕ) := {{0}, {1}, {2}, {0, 1, 2}}
private def parts := Finpartition.atomise ({0, 1, 2} : Finset ℕ) {{2}}

example : IsHierarchy {0, 1, 2} star ∧ Separates star parts {{2}} := by
  exact ⟨by unfold IsHierarchy; decide, by decide, rfl⟩

example : HasColor star parts {0, 1, 2} {0, 1} ∧ HasColor star parts {2} {2} ∧
    ¬HasColor star parts {0, 1, 2} {2} := by
  unfold HasColor
  decide

example : QuotientArc {0, 1} {2} ({{2}} : Finset (Finset ℕ)) ∧
    ¬QuotientArc {2} {0, 1} ({{2}} : Finset (Finset ℕ)) := by
  unfold QuotientArc FitchArc
  decide

-- On a cherry, opposite cuts produce the same partition but disagree on the ordered arc.
private def cherry : Finset (Finset ℕ) := {{0}, {1}, {0, 1}}
private def splitParts := Finpartition.atomise ({0, 1} : Finset ℕ) {{0}}

example : Classifies cherry splitParts (QuotientArc {0} {1}) False False True := by
  have h₀ : Separates cherry splitParts {{0}} := ⟨by decide, rfl⟩
  have h₁ : Separates cherry splitParts {{1}} := by
    refine ⟨by decide, ?_⟩
    apply Finpartition.ext
    decide
  have absent : ¬QuotientArc {0} {1} ({{0}} : Finset (Finset ℕ)) := by
    unfold QuotientArc FitchArc
    decide
  have present : QuotientArc {0} {1} ({{1}} : Finset (Finset ℕ)) := by
    unfold QuotientArc FitchArc
    decide
  exact ⟨iff_false_intro (fun h => absent (h _ h₀)),
    iff_false_intro (fun h => h _ h₁ present), iff_true_intro ⟨⟨_, h₁, present⟩, ⟨_, h₀, absent⟩⟩⟩

-- The two size words and the first out-of-bounds word are independent of the numbering.
example {α : Type*} [DecidableEq α] {L : Finset α} (T : Finset (Finset α))
    (P : Finpartition L) (v : Fin T.card ≃ ↥T) (b : Fin P.parts.card ≃ ↥P.parts) :
    inputWord T P v b 0 = T.card ∧ inputWord T P v b 1 = P.parts.card ∧
      inputWord T P v b (2 * T.card + 2) = 0 := by
  refine ⟨rfl, rfl, ?_⟩
  simp [inputWord]

end DomainsTest.Biology.Phylogenetics.FitchOrientation
