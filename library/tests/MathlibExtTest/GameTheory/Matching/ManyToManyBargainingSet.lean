/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.ManyToManyBargainingSet
import Mathlib.Tactic

/-!
# Tests for the individually rational core and the bargaining set

One worker and one firm, each preferring the other to no partner.

* The matching of the two is individually rational, has no block, so it is in the individually
  rational core, the setwise-stable set and the bargaining set, and it is a fixed point.
* The empty matching is individually rational, but the two form a setwise block of it, which is an
  objection with no counterobjection, so it is in neither the setwise-stable set nor the
  bargaining set.
-/

open Finset MathlibExt.Order MathlibExt.GameTheory.ManyToManyMatching

namespace MathlibExtTest.GameTheory.ManyToManyBargainingSet

-- Two sets of partners of one agent with the same number of members are equal.
theorem eq_of_card_eq : ∀ A B : Finset Unit, A.card = B.card → A = B := by decide

-- The preference for a partner over none, on the sets of partners of one agent.
def pref : StrictTotalOrder (Finset Unit) :=
  StrictTotalOrder.mk (fun A B => B.card < A.card) (fun A => lt_irrefl A.card)
    (fun h₁ h₂ => lt_trans h₂ h₁) (fun {A B} h => by
      rcases lt_trichotomy A.card B.card with h1 | h1 | h1
      · exact Or.inr h1
      · exact absurd (eq_of_card_eq A B h1) h
      · exact Or.inl h1)

instance : DecidableRel pref.lt := fun A B => inferInstanceAs (Decidable (B.card < A.card))

-- The market of one worker and one firm with that preference.
def market : Market Unit Unit := ⟨fun _ => pref, fun _ => pref⟩

-- The matching of the worker with the firm.
def full : Matching Unit Unit := ⟨fun _ => {()}, fun _ => {()}, by simp⟩

-- The empty matching.
def empty : Matching Unit Unit := ⟨fun _ => ∅, fun _ => ∅, by simp⟩

theorem choice_singleton : choice pref {()} = {()} :=
  choice_eq_of_forall_lt pref subset_rfl (by decide)

theorem choice_empty : choice pref ∅ = ∅ :=
  choice_eq_of_forall_lt pref subset_rfl (by decide)

-- No set of partners is preferred to a partner.
theorem not_lt_singleton (A : Finset Unit) : ¬ pref.lt A {()} := by
  revert A
  decide

theorem full_isIndividuallyRational : full.IsIndividuallyRational market :=
  ⟨fun _ => choice_singleton, fun _ => choice_singleton⟩

theorem full_isSetwiseStable : full.IsSetwiseStable market := by
  refine ⟨full_isIndividuallyRational, fun W' F' μ' h => ?_⟩
  rcases h.1 with ⟨w, hw⟩ | ⟨f, hf⟩
  · exact not_lt_singleton _ (h.2.1 w hw).2.1
  · exact not_lt_singleton _ (h.2.2 f hf).2.1

example : full.IsIndividuallyRationalCore market := by
  refine ⟨full_isIndividuallyRational, fun W' F' μ' h => ?_⟩
  rcases h.1.2.2.2 with ⟨w, -, hw⟩ | ⟨f, -, hf⟩
  · exact not_lt_singleton _ hw
  · exact not_lt_singleton _ hf

theorem full_isInBargainingSet : full.IsInBargainingSet market := by
  refine ⟨full_isIndividuallyRational, fun W' F' μ' h => ?_⟩
  exfalso
  rcases h.1 with ⟨w, hw⟩ | ⟨f, hf⟩
  · exact not_lt_singleton _ (h.2.1 w hw).2
  · exact not_lt_singleton _ (h.2.2 f hf).2

example : full.toPreMatching ∈ market.fixPointSet :=
  (setwiseStable_and_bargainingSet_subset_fixPointSet market).1 ⟨full, full_isSetwiseStable, rfl⟩

example : full.toPreMatching ∈ market.fixPointSet :=
  (setwiseStable_and_bargainingSet_subset_fixPointSet market).2 ⟨full, full_isInBargainingSet, rfl⟩

example : empty.IsIndividuallyRational market :=
  ⟨fun _ => choice_empty, fun _ => choice_empty⟩

-- The worker and the firm form a setwise block of the empty matching.
theorem empty_isSetwiseBlock : empty.IsSetwiseBlock market {()} {()} full := by
  refine ⟨Or.inl (singleton_nonempty ()), fun w _ => ?_, fun f _ => ?_⟩
  · exact ⟨by simp [full, empty],
      (by decide : (∅ : Finset Unit).card < ({()} : Finset Unit).card), choice_singleton⟩
  · exact ⟨by simp [full, empty],
      (by decide : (∅ : Finset Unit).card < ({()} : Finset Unit).card), choice_singleton⟩

example : ¬ empty.IsSetwiseStable market := fun h => h.2 _ _ _ empty_isSetwiseBlock

example : ¬ empty.IsInBargainingSet market := by
  intro h
  obtain ⟨W'', F'', μ'', hobj, -, -⟩ := h.2 {()} {()} full
    ⟨empty_isSetwiseBlock.1, fun w hw => ⟨(empty_isSetwiseBlock.2.1 w hw).1,
      (empty_isSetwiseBlock.2.1 w hw).2.1⟩, fun f hf => ⟨(empty_isSetwiseBlock.2.2 f hf).1,
      (empty_isSetwiseBlock.2.2 f hf).2.1⟩⟩
  rcases hobj.1 with ⟨w, hw⟩ | ⟨f, hf⟩
  · exact not_lt_singleton _ (hobj.2.1 w hw).2
  · exact not_lt_singleton _ (hobj.2.2 f hf).2

end MathlibExtTest.GameTheory.ManyToManyBargainingSet
