/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LIdealLatticeTheoryKourovka5Problem20
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Monoid.TypeTags

open MathlibExt.GroupTheory.LIdealLatticeTheoryKourovka5Problem20Wanted

-- No computable Boolean test recognises the sentences true in all lattices of `l`-ideals.
example : ¬ ∃ f : LatticeSentence → Bool, Computable f ∧
    ∀ φ : LatticeSentence, f φ = true ↔
      ∀ (G : Type) [CommGroup G] [Lattice G] [IsOrderedMonoid G], φ.HoldsIn G := by
  rintro ⟨f, hf, h⟩
  exact lIdealLatticeTheoryDecidable_refuted
    (ComputablePred.computable_iff.mpr ⟨f, hf, funext fun φ => propext (h φ).symm⟩)

-- The sentence "there is a least element" belongs to the theory.
example (G : Type) [CommGroup G] [Lattice G] [IsOrderedMonoid G] :
    LatticeSentence.HoldsIn ([false, true], [[(true, (0, 1))]]) G := by
  refine ⟨⊥, fun a ha b hb => ?_, fun H _ => ?_⟩
  · rw [Subgroup.mem_bot.mp ha, mabs_one] at hb
    exact Subgroup.mem_bot.mpr (((le_mabs_self b).trans hb).antisymm
      (inv_le_one'.mp ((inv_le_mabs b).trans hb)))
  · simp [realizeFrom]

-- The sentence "there is only one element" does not: the integers have two `l`-ideals.
example : ¬ LatticeSentence.HoldsIn ([true, true], [[(true, (0, 1))]]) (Multiplicative ℤ) := by
  intro h
  have := h ⊤ (fun _ _ _ _ => Subgroup.mem_top _) ⊥ fun a ha b hb => ?_
  · simp [realizeFrom] at this
  · rw [Subgroup.mem_bot.mp ha, mabs_one] at hb
    exact Subgroup.mem_bot.mpr (((le_mabs_self b).trans hb).antisymm
      (inv_le_one'.mp ((inv_le_mabs b).trans hb)))
