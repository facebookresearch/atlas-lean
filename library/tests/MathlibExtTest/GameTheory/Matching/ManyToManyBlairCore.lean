/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.Matching.ManyToManyBlairCore
import Mathlib.Tactic

/-!
# Tests for the Blair core of many-to-many matching

One worker and one firm, each preferring the other to nobody. The matching of the two is in the
Blair core: no agent can do strictly better in Blair's relation than with its partner. The empty
matching is not: the two form a Blair block, which is also a block, so the empty matching is not
in the core either. Every core matching is in the Blair core.
-/

namespace MathlibExt.GameTheory.ManyToManyBlairCoreTests

open Finset MathlibExt.Order MathlibExt.GameTheory.ManyToManyMatching

/-- The strict total order of an injective rank function, smaller ranks first. -/
def ofRank {α : Type*} (r : α → ℕ) (hr : Function.Injective r) : StrictTotalOrder α where
  lt a b := r a < r b
  irrefl _ := lt_irrefl _
  trans h1 h2 := h1.trans h2
  total {a b} hab := by
    rcases lt_trichotomy (r a) (r b) with h | h | h
    · exact Or.inl h
    · exact absurd (hr h) hab
    · exact Or.inr h

/-- The ranks of an agent with one possible partner: the partner first, then nobody. -/
def rankOne : Finset (Fin 1) → ℕ := fun A => if A = {0} then 0 else 1

theorem rankOne_injective : Function.Injective rankOne := by decide

/-- An agent who prefers its one possible partner to nobody. -/
def wantsPartner : StrictTotalOrder (Finset (Fin 1)) := ofRank rankOne rankOne_injective

/-- One worker and one firm, each preferring the other to nobody. -/
def market : Market (Fin 1) (Fin 1) := ⟨fun _ => wantsPartner, fun _ => wantsPartner⟩

/-- The empty matching. -/
def emptyMatching : Matching (Fin 1) (Fin 1) := ⟨fun _ => ∅, fun _ => ∅, by simp⟩

/-- The matching of the worker and the firm. -/
def fullMatching : Matching (Fin 1) (Fin 1) := ⟨fun _ => {0}, fun _ => {0}, by decide⟩

theorem choice_singleton : choice wantsPartner {0} = {0} := by
  refine choice_eq_of_forall_lt wantsPartner subset_rfl fun T hT hne => ?_
  have hT0 : T = ∅ := by
    rcases subset_singleton_iff.mp hT with h | h
    · exact h
    · exact absurd h hne
  subst hT0
  change rankOne {0} < rankOne ∅
  decide

/-- No set is strictly above the partner in Blair's relation. -/
theorem not_blairStrictPref (A : Finset (Fin 1)) : ¬ BlairStrictPref wantsPartner A {0} := by
  rintro ⟨hne, h⟩
  have hA : ∀ B : Finset (Fin 1), B ∪ {0} = {0} := by decide
  rw [hA A, choice_singleton] at h
  exact hne h

/-- The partner is strictly above nobody in Blair's relation. -/
theorem blairStrictPref_singleton : BlairStrictPref wantsPartner {0} ∅ :=
  ⟨by decide, by rw [union_empty, choice_singleton]⟩

/-- The matching of the two is in the Blair core. -/
example : fullMatching.IsBlairCore market := by
  intro W' F' μ' hb
  rcases hb.2.2.2 with ⟨w, -, hs⟩ | ⟨f, -, hs⟩
  · exact not_blairStrictPref _ hs
  · exact not_blairStrictPref _ hs

/-- The worker and the firm form a Blair block of the empty matching. -/
theorem isBlairBlock_empty : emptyMatching.IsBlairBlock market {0} {0} fullMatching :=
  ⟨Or.inl ⟨0, mem_singleton_self 0⟩,
    fun _ _ => ⟨subset_rfl, (blairWeakPref_iff.mpr (Or.inr blairStrictPref_singleton))⟩,
    fun _ _ => ⟨subset_rfl, (blairWeakPref_iff.mpr (Or.inr blairStrictPref_singleton))⟩,
    Or.inl ⟨0, mem_singleton_self 0, blairStrictPref_singleton⟩⟩

/-- So the empty matching is not in the Blair core. -/
example : ¬ emptyMatching.IsBlairCore market := fun h => h _ _ _ isBlairBlock_empty

/-- The Blair block is a block, so the empty matching is not in the core either. -/
example : ¬ emptyMatching.IsCore market := fun h => h _ _ _ isBlairBlock_empty.isBlock

/-- Every core matching is in the Blair core. -/
example {W F : Type*} [DecidableEq W] [DecidableEq F] (m : Market W F) (μ : Matching W F)
    (h : μ.IsCore m) : μ.IsBlairCore m :=
  h.isBlairCore

end MathlibExt.GameTheory.ManyToManyBlairCoreTests
