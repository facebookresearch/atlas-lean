/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Functor.KanExtension.GroupoidFibration
import Mathlib.CategoryTheory.Category.Preorder

/-! Equivalences of categories are fibrations in groupoids up to isomorphism; a functor whose
essential image misses the source of an arrow to an object of its image is not one. -/

open CategoryTheory

universe v₁ v₂ u₁ u₂

example {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (T : C ⥤ D)
    [T.IsEquivalence] : T.IsGroupoidFibration where
  exists_lift {U P} g :=
    ⟨T.objPreimage P, T.objObjPreimageIso P, T.preimage ((T.objObjPreimageIso P).hom ≫ g),
      T.map_preimage _⟩
  existsUnique_hom f₁ f₂ h w :=
    ⟨T.preimage h, ⟨T.map_preimage h, T.map_injective (by rw [T.map_comp, T.map_preimage, w])⟩,
      fun k hk => T.map_injective (by rw [hk.1, T.map_preimage])⟩

example (T : Discrete PUnit.{1} ⥤ ℕ) (hT : ∀ V, T.obj V = 1) : ¬T.IsGroupoidFibration := by
  intro h
  obtain ⟨V, e, -⟩ := h.exists_lift (U := ⟨⟨⟩⟩) (P := 0) (homOfLE (Nat.zero_le _))
  exact absurd (leOfHom e.hom) (by rw [hT]; decide)
