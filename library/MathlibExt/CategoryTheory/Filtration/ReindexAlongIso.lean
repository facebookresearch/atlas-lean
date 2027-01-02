/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Filtration.Basic

/-! Reindexing a filtration with an isomorphism of its underlying object. -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace CategoryTheory.FilteredObject

universe u v uI vI uJ vJ

variable {C : Type u} [Category.{v} C] {I : Type uI} [Category.{vI} I]
  {J : Type uJ} [Category.{vJ} J]

/-- Reindex the same filtration and postcompose its inclusions with the given isomorphism. -/
def reindexAlongIso (F : FilteredObject C I) (K : J ⥤ I) {Y : C} (e : F.X ≅ Y) :
    FilteredObject C J := by
  let h : Mono e.hom := mono_of_mono_fac e.hom_inv_id
  exact
    { X := Y
      filtration.toMonoOver := K ⋙ F.filtration.toMonoOver ⋙ @MonoOver.map C _ _ _ e.hom h }

/-- The square of the postcomposed inclusions is already a square of the reindexed filtration. -/
def reindexAlongIsoSquare (F G : FilteredObject C I) (K : J ⥤ I) {Y Z : C}
    (eF : F.X ≅ Y) (eG : G.X ≅ Z) (j : J)
    (s : Arrow.mk (F.filtration.ι.app (K.obj j) ≫ eF.hom) ⟶
      Arrow.mk (G.filtration.ι.app (K.obj j) ≫ eG.hom)) :
    Arrow.mk ((reindexAlongIso F K eF).filtration.ι.app j) ⟶
      Arrow.mk ((reindexAlongIso G K eG).filtration.ι.app j) := s

end CategoryTheory.FilteredObject
