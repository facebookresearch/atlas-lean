/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Preference.MultipleRationales
import Mathlib.Tactic.NormNum

/-! # Tests for rationalization by multiple rationales -/

namespace DomainsTest.Economics.Preference.MultipleRationales

open Domains.Economics.Preference.MultipleRationales
open MathlibExt.Order

-- The restricted-domain definition works with no observed menus and no rationales.
example (c : ChoiceOn (∅ : Set (Menu (Fin 3)))) :
    Rationalizes c (Fin.elim0 : Fin 0 → StrictTotalOrder (Fin 3)) := by
  intro A
  exact A.property.elim

-- The rationalization number is defined on a restricted domain; with no observed menus it is zero.
example (c : ChoiceOn (∅ : Set (Menu (Fin 3)))) : rationalizationNumber c = 0 :=
  Nat.eq_zero_of_le_zero ((rationalizationNumber_spec c).2
    (Fin.elim0 : Fin 0 → StrictTotalOrder (Fin 3)) fun A => A.property.elim)

-- A singleton universe has exactly one rationale, not zero.
example (c : Choice (Fin 1)) : rationalizationNumber c = 1 := by
  obtain ⟨h₁, h₂⟩ := rationalizationNumber_bounds c
  exact le_antisymm (by simpa using h₂) h₁

private abbrev pairMenu : (Set.univ : Set (Menu (Fin 3))) :=
  ⟨⟨{0, 1}, ⟨0, by simp⟩⟩, Set.mem_univ _⟩

private abbrev fullMenu : (Set.univ : Set (Menu (Fin 3))) :=
  ⟨⟨Set.univ, Set.univ_nonempty⟩, Set.mem_univ _⟩

private noncomputable def conflictingChoice : Choice (Fin 3) := fun A => by
  classical
  exact if h₁ : A.val.val = {0, 1} then ⟨1, by rw [h₁]; simp⟩
    else if h₀ : (0 : Fin 3) ∈ A.val.val then ⟨0, h₀⟩
    else ⟨A.val.property.choose, A.val.property.choose_spec⟩

-- The pair picks 1, but the larger menu picks 0 while keeping 1 available. A single strict
-- order would have to rank 0 below 1 and 1 below 0.
example : 2 ≤ rationalizationNumber conflictingChoice := by
  have hpair : (conflictingChoice pairMenu).val = (1 : Fin 3) := by
    simp [conflictingChoice]
  have hfull : (conflictingChoice fullMenu).val = (0 : Fin 3) := by
    have hne : (Set.univ : Set (Fin 3)) ≠ {0, 1} := by
      intro h
      have h₂ : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h ▸ Set.mem_univ _
      simp at h₂
    simp [conflictingChoice, hne]
  have hnot : rationalizationNumber conflictingChoice ≠ 1 := by
    intro h
    obtain ⟨order, ho⟩ := (rationalizationNumber_eq_one_iff conflictingChoice).mp h
    have hp := ho pairMenu 0 (by simp) (by rw [hpair]; decide)
    have hf := ho fullMenu 1 (Set.mem_univ _) (by rw [hfull]; decide)
    rw [hpair] at hp
    rw [hfull] at hf
    exact order.irrefl 0 (order.trans hp hf)
  have hpos := (rationalizationNumber_bounds conflictingChoice).1
  omega

end DomainsTest.Economics.Preference.MultipleRationales
