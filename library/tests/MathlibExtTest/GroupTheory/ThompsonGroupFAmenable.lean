/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ThompsonGroupFAmenable
import Mathlib.Algebra.Group.Equiv.Opposite

/-! # Tests for the nonamenability of Thompson's group -/

namespace MathlibExtTest.GroupTheory.ThompsonGroupFAmenable

open CannonFloydParry (ThompsonGroupF)
open MathlibExt.GroupTheory.ThompsonGroupFAmenableWanted
open scoped Pointwise symmDiff

-- The refuted statement is the Følner condition itself.
example : ¬ IsAmenable ThompsonGroupF := conjecture_refuted

-- Finite groups are amenable, so the presented group is infinite and is not `S₃`.
example : Infinite ThompsonGroupF :=
  not_finite_iff_infinite.mp fun _ => conjecture_refuted (isAmenable_of_finite _)

example : IsEmpty (ThompsonGroupF ≃* Equiv.Perm (Fin 3)) :=
  ⟨fun e => conjecture_refuted <|
    have := Finite.of_equiv _ e.symm.toEquiv
    isAmenable_of_finite _⟩

open scoped Classical in
-- A fixed finite set of nontrivial elements moves every nonempty finite set by ≥ ε|F|.
example : ∃ (K : Finset ThompsonGroupF) (ε : ℝ), 0 < ε ∧ 1 ∉ K ∧
    ∀ F : Finset ThompsonGroupF, F.Nonempty →
      ∃ s ∈ K, ε * (F.card : ℝ) ≤ (((s • F) ∆ F).card : ℝ) := by
  have h := conjecture_refuted
  simp only [conjecture, IsAmenable] at h
  push Not at h
  obtain ⟨K, ε, hε, h⟩ := h
  refine ⟨K.erase 1, ε, hε, Finset.notMem_erase _ _, fun F hF => ?_⟩
  obtain ⟨s, hs, hle⟩ := h F hF
  have hcard : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  refine ⟨s, Finset.mem_erase.mpr ⟨?_, hs⟩, (le_div_iff₀ hcard).mp hle⟩
  rintro rfl
  simp only [one_smul, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty, Nat.cast_zero,
    zero_div] at hle
  exact absurd hε (not_lt.mpr hle)

private theorem isAmenable_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (h : IsAmenable H) : IsAmenable G := by
  classical
  intro K ε hε
  obtain ⟨F, hF, hK⟩ := h (K.image e) ε hε
  refine ⟨F.image e.symm, hF.image _, fun s hs => ?_⟩
  have hsmul : s • F.image e.symm = (e s • F).image e.symm := by
    ext g
    simp only [Finset.mem_smul_finset, Finset.mem_image, smul_eq_mul]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨e s * x, ⟨x, hx, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨e.symm x, ⟨x, hx, rfl⟩, by simp⟩
  have hlt := hK (e s) (Finset.mem_image_of_mem e hs)
  rw [hsmul, ← Finset.image_symmDiff _ _ e.symm.injective,
    Finset.card_image_of_injective _ e.symm.injective,
    Finset.card_image_of_injective _ e.symm.injective]
  convert hlt

-- The Følner condition fails for the opposite group too, that is, for right translations.
example : ¬ IsAmenable ThompsonGroupFᵐᵒᵖ := fun h =>
  conjecture_refuted (isAmenable_of_mulEquiv (MulEquiv.inv' ThompsonGroupF) h)

end MathlibExtTest.GroupTheory.ThompsonGroupFAmenable
