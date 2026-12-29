/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FoxCalculus

open MathlibExt.GroupTheory.FoxCalculus MonoidAlgebra

-- The two occurrences of the first generator have different prefixes.
example (G : Type) [Group G] (φ : FreeGroup Bool →* G) :
    deriv ℤ φ true (FreeGroup.of true * FreeGroup.of false * FreeGroup.of true) =
      1 + of ℤ G (φ (FreeGroup.of true * FreeGroup.of false)) := by
  obtain ⟨hm, hv⟩ := (eq_deriv_iff ℤ φ true _).mp rfl
  rw [hm, hm, hv, hv]
  simp

-- Differentiating a generator in its own direction gives the unit of the free group ring.
example : linearDeriv ℤ true (of ℤ _ (FreeGroup.of true)) = 1 := by
  have h := ((eq_deriv_iff ℤ (MonoidHom.id (FreeGroup Bool)) true _).mp rfl).2 true
  simp [linearDeriv, h, coeff_single]

-- The presentation maps also make sense for no generators or no relators.
example (G : Type) [Group G] (P : Group.Presentation G Empty) :
    (WantedExt.RepresentationTheory.AugmentationIdeal.augmentationIdeal G ℤ).val.2 = ⊥ := by
  rw [← (presentation_exact P ℤ).2]
  apply LinearMap.range_eq_bot.mpr
  apply LinearMap.ext
  intro a
  simp [Fintype.linearCombination_apply]

example {X G : Type} [Group G] [Fintype X] [DecidableEq X]
    (P : Group.Presentation G X) (h : P.rel = ∅) :
    Function.Injective (Fintype.linearCombination ℤ[G]
      fun x => of ℤ G (P.lift (FreeGroup.of x)) - 1) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.exact_iff.mp (presentation_exact P ℤ).1,
    Finsupp.range_linearCombination]
  have : IsEmpty P.rel := by rw [h]; infer_instance
  simp
