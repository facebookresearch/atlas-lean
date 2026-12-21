/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.Matching.ManyToManyBlockCycles
import Mathlib.Tactic

/-!
# Tests for acceptance–rejection cycles in blocks of many-to-many fixed points

One worker and one firm who each prefer the other to nobody. Their preferences are substitutable,
and the matching of the two is a fixed point of the operator `T`. Every link of the market is
already a link of that matching, and no acceptance–rejection cycle runs through links outside it.
By the theorem, the matching of the two has no block: it is a core matching.
-/

namespace MathlibExt.GameTheory.ManyToManyBlockCyclesTests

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

/-- The rank of a set of partners among `Fin 1`: the full set first, then the empty set. -/
def rankOne : Finset (Fin 1) → ℕ := fun A => if A = {0} then 0 else 1

theorem rankOne_injective : Function.Injective rankOne := by decide

/-- The preference of an agent who prefers its one possible partner to nobody. -/
def wantsPartner : StrictTotalOrder (Finset (Fin 1)) := ofRank rankOne rankOne_injective

/-- One worker and one firm, each preferring the other to nobody. -/
def market : Market (Fin 1) (Fin 1) := ⟨fun _ => wantsPartner, fun _ => wantsPartner⟩

theorem choice_singleton : choice wantsPartner {0} = {0} := by
  apply choice_eq_of_forall_lt wantsPartner subset_rfl
  intro T hT hne
  have hT0 : T = ∅ := by
    rcases subset_singleton_iff.mp hT with h | h
    · exact h
    · exact absurd h hne
  subst hT0
  change rankOne {0} < rankOne ∅
  decide

/-- The matching of the worker and the firm. -/
def fullMatching : Matching (Fin 1) (Fin 1) := ⟨fun _ => {0}, fun _ => {0}, by decide⟩

/-- As a pre-matching, the matching of the two is a fixed point of `T`. -/
theorem fullMatching_mem_fixPointSet : fullMatching.toPreMatching ∈ market.fixPointSet := by
  have hU : ∀ f, market.willingWorkers fullMatching.toPreMatching f = {0} := by
    intro f
    ext w
    fin_cases w; fin_cases f
    simp [Market.willingWorkers, fullMatching, Matching.toPreMatching, market, choice_singleton]
  have hV : ∀ w, market.willingFirms fullMatching.toPreMatching w = {0} := by
    intro w
    ext f
    fin_cases w; fin_cases f
    simp [Market.willingFirms, fullMatching, Matching.toPreMatching, market, choice_singleton]
  change market.operator fullMatching.toPreMatching = fullMatching.toPreMatching
  unfold Market.operator
  simp only [hU, hV]
  simp [market, choice_singleton, fullMatching, Matching.toPreMatching]

/-- The preference of an agent who prefers its one possible partner to nobody is substitutable. -/
theorem wantsPartner_isSubstitutable : IsSubstitutable wantsPartner := by
  intro S S' _ b hb
  have h : insert b S = insert b S' := by
    ext x
    fin_cases x
    fin_cases b
    simp
  rwa [h]

/-- By the theorem, the matching of the worker and the firm has no block. -/
example : fullMatching.IsCore market := by
  intro W' F' μ' hb
  obtain ⟨K, w, f, ⟨hK, -⟩, hlinks⟩ := exists_isAcceptanceRejectionCycle_of_isBlock market
    (fun _ => wantsPartner_isSubstitutable) (fun _ => wantsPartner_isSubstitutable)
    fullMatching_mem_fixPointSet hb
  obtain ⟨-, -, -, hnot, -⟩ := hlinks 0 hK
  apply hnot
  have h0 : f 0 = 0 := Subsingleton.elim _ _
  simp [fullMatching, h0]

end MathlibExt.GameTheory.ManyToManyBlockCyclesTests
