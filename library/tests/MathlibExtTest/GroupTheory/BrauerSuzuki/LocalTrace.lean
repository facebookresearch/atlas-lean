/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BrauerSuzuki.LocalTrace

open BrauerSuzuki QuaternionGroup

-- At n = 0 the parameter is still one, and xa 0 generates the cyclic group of order four.
example {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    (e : (P : Subgroup G) ≃* QuaternionGroup 1) :
    ∃ ρ : Representation ℂ P (Fin 2 → ℂ), ρ.character (e.symm (xa 0)) = 0 := by
  obtain ⟨ρ, _, _, _, _, hz, _⟩ := local_trace 0 P ⟨e⟩
  exact ⟨ρ, (hz _).mpr ((e.symm.orderOf_eq _).trans (orderOf_xa _))⟩

-- In Q₈ both cosets contain elements of order four, and their squares are involutions.
example {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    (e : (P : Subgroup G) ≃* QuaternionGroup 2) :
    ∃ ρ : Representation ℂ P (Fin 2 → ℂ),
      ρ.character (e.symm (a 1)) = 0 ∧ ρ.character (e.symm (xa 0)) = 0 ∧
      ρ.character (e.symm (xa 0) ^ 2) = -2 := by
  obtain ⟨ρ, _, _, _, hneg, hz, _⟩ := local_trace 3 P ⟨e⟩
  refine ⟨ρ, (hz _).mpr ?_, (hz _).mpr ?_, (hneg _).mpr ?_⟩
  · rw [e.symm.orderOf_eq, orderOf_a_one]
  · rw [e.symm.orderOf_eq, orderOf_xa]
  · rw [orderOf_pow, e.symm.orderOf_eq, orderOf_xa]
    decide

-- The cardinal bound is sharp for Q₈ itself.
example : Nat.card (⊤ : Subgroup (QuaternionGroup 2)) = 8 := by
  apply le_antisymm
  · apply card_le_eight
    intro x
    apply Subtype.ext
    change (x.val : QuaternionGroup 2) ^ 4 = 1
    have h := Monoid.pow_exponent_eq_one x.val
    rw [QuaternionGroup.exponent] at h
    exact h
  · rw [Subgroup.card_top, Nat.card_eq_fintype_card, QuaternionGroup.card]
