/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LocallyFiniteSimpleAbsolutelySimpleKourovka11Problem108

/-! # An intermediate term in a Kurosh composition series -/

open MathlibExt.GroupTheory.GroupClassesShared (IsLocallyFinite)
open MathlibExt.GroupTheory.LocallyFiniteSimpleAbsolutelySimpleKourovka11Problem108Wanted

-- The refutation supplies a locally finite simple group and a series containing
-- a proper nontrivial subgroup, not merely a failure of closure at an endpoint.
example : ∃ (G : Type) (_ : Group G), IsLocallyFinite G ∧ IsSimpleGroup G ∧
    ∃ S : Set (Subgroup G), IsCompositionSeries S ∧ ∃ A ∈ S, ⊥ < A ∧ A < ⊤ := by
  by_contra h
  apply locallyFiniteSimpleIsAbsolutelySimple_refuted
  intro G gG hG hs S hS
  ext A
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro ha
    by_contra! hn
    exact h ⟨G, gG, hG, hs, S, hS, A, ha, hn.1.bot_lt, hn.2.lt_top⟩
  · rintro (rfl | rfl)
    · exact hS.1
    · exact hS.2.1
