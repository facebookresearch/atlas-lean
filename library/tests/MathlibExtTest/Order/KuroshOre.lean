/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.KuroshOre
import MathlibExt.Order.ForbiddenSublattices

/-!
# Tests for the Kurosh–Ore theorem

The empty decomposition and two distinct decompositions of the top of the modular diamond.
-/

namespace MathlibExtTest.Order.KuroshOre

open MathlibExt.Order.ForbiddenSublattices

example {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] {s : Finset L}
    (hs : s.sup id = ⊥) (hi : ∀ x ∈ s, SupIrred x) (hm : ∀ u ⊂ s, u.sup id ≠ ⊥) : s = ∅ := by
  have h := IsModularLattice.kurosh_ore hs Finset.sup_empty hi (by simp) hm (by simp)
  exact Finset.card_eq_zero.mp h.1

local instance instOrderBotM₃ : OrderBot M₃ where
  bot := .bot
  bot_le _ := Or.inl rfl

local instance instIsModularLatticeM₃ : IsModularLattice M₃ :=
  ⟨fun {x} y {z} => by cases x <;> cases y <;> cases z <;> decide⟩

-- Exchanging a in {a, b} against {b, c} must give a summand distinct from b.
example : ∃ y ∈ ({.b, .c} : Finset M₃), y ≠ .b ∧ y ⊔ .b = .top := by
  have atoms : ∀ z ∈ ({.a, .b, .c} : Finset M₃), SupIrred z := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro z (rfl | rfl | rfl)
    all_goals
      refine ⟨fun h => ?_, ?_⟩
      · cases h.eq_bot
      · intro u v
        cases u <;> cases v <;> decide
  have minimal (s : Finset M₃) (h : ∀ z ∈ s, ¬ M₃.top ≤ (s.erase z).sup id) :
      ∀ u ⊂ s, u.sup id ≠ M₃.top := by
    intro u hu he
    obtain ⟨z, hz, hsub⟩ := Finset.ssubset_iff_exists_subset_erase.mp hu
    exact h z hz (he.ge.trans (Finset.sup_mono hsub))
  have h := IsModularLattice.kurosh_ore (s := {M₃.a, .b}) (t := {.b, .c}) (a := .top)
    (by decide) (by decide) (fun z hz => atoms z (by simp at hz ⊢; tauto))
    (fun z hz => atoms z (Finset.mem_insert_of_mem hz))
    (minimal _ (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro z (rfl | rfl) <;> decide))
    (minimal _ (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro z (rfl | rfl) <;> decide))
  obtain ⟨y, hy, hj, _⟩ := h.2 .a (by decide)
  have he : y ⊔ M₃.b = .top := by
    rw [Finset.sup_insert, Finset.erase_insert (by decide), Finset.sup_singleton] at hj
    exact hj
  refine ⟨y, hy, ?_, he⟩
  rintro rfl
  rw [sup_idem] at he
  cases he

end MathlibExtTest.Order.KuroshOre
