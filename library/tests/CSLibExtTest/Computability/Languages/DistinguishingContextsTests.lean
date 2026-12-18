/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.DistinguishingContexts

/-! # Prefixes and suffixes in distinguishability tests -/

open Cslib.Language

-- A suffix alone never distinguishes these words for this language, but a prefix does.
example : (∀ v : List Bool, [false] ++ v ∉ ({[true, false]} : Language Bool) ∧
    [false, false] ++ v ∉ ({[true, false]} : Language Bool)) ∧
    [true] ++ [false] ∈ ({[true, false]} : Language Bool) ∧
    [true] ++ [false, false] ∉ ({[true, false]} : Language Bool) := by
  refine ⟨fun v => ⟨?_, ?_⟩, rfl, ?_⟩
  · change false :: v ≠ [true, false]
    simp
  · change false :: false :: v ≠ [true, false]
    simp
  · change [true, false, false] ≠ [true, false]
    decide

-- The two contexts may be distinct and neither has to be nonempty.
example {L : Language Bool} {F : Set (List Bool)} (hF : F.Infinite)
    (h : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∃ u v : List Bool, u ++ x ++ v ∈ L ∧ u ++ y ++ v ∉ L) :
    ¬ L.IsRegular := by
  apply not_isRegular_of_distinguishing_contexts hF
  intro x hx y hy hne
  obtain ⟨u, v, hx', hy'⟩ := h x hx y hy hne
  exact ⟨u, v, fun e => hy' (e.mp hx')⟩

#print axioms Cslib.Language.card_le_of_distinguishing_contexts
#print axioms Cslib.Language.not_isRegular_of_distinguishing_contexts
#print axioms Cslib.Language.not_isRegular_of_distinguishing_prefixes
