/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ObjectUnitInsertion
import Batteries.Tactic.Lint

/-! The native naturality families keep the complete raw unit insertion at independent universes. -/

open CategoryTheory CategoryTheory.Category CategoryTheory.Bicategory CategoryTheory.Pseudofunctor

universe uB vB wB

variable {B : Type uB} [Bicategory.{wB, vB} B] {x y z t x₁ y₁ z₁ : B}
  (E : y ≌ t) (f : x ⟶ y) (g : y ⟶ z)

example : (objectUnitInsertionLeftNatIso E g).app f =
    whiskerLeftIso f (λ_ g).symm ≪≫
      whiskerLeftIso f (whiskerRightIso E.unit g) ≪≫
      whiskerLeftIso f (α_ E.hom E.inv g) ≪≫ (α_ f E.hom (E.inv ≫ g)).symm :=
  objectUnitInsertionLeftNatIso_app E f g

example : (objectUnitInsertionRightNatIso E f).app g =
    whiskerLeftIso f (λ_ g).symm ≪≫
      whiskerLeftIso f (whiskerRightIso E.unit g) ≪≫
      whiskerLeftIso f (α_ E.hom E.inv g) ≪≫ (α_ f E.hom (E.inv ≫ g)).symm :=
  objectUnitInsertionRightNatIso_app E f g

example {g' : y ⟶ z} (X : g ≅ g') :
    whiskerLeftIso f X ≪≫ objectUnitInsertion E f g' =
      objectUnitInsertion E f g ≪≫
        whiskerLeftIso (f ≫ E.hom) (whiskerLeftIso E.inv X) := by
  apply Iso.ext
  exact objectUnitInsertion_naturality_right E f X.hom

example (I : x ≌ x₁) (J : y ≌ y₁) (K : z ≌ z₁) :
    (conjugationCompositionLeftNatIso I J K g).app f =
      (conjugationCompositionRightNatIso I J K f).app g := by
  rw [conjugationCompositionLeftNatIso_app, conjugationCompositionRightNatIso_app]

#print axioms objectUnitInsertionLeftNatIso
#print axioms objectUnitInsertionRightNatIso
#print axioms objectUnitInsertionLeftNatIso_app
#print axioms objectUnitInsertionRightNatIso_app
#print axioms objectUnitInsertion_naturality_left
#print axioms objectUnitInsertion_naturality_right
#print axioms conjugationCompositionLeftNatIso
#print axioms conjugationCompositionRightNatIso
#print axioms conjugationCompositionLeftNatIso_app
#print axioms conjugationCompositionRightNatIso_app
#print axioms conjugationComposition_naturality_left
#print axioms conjugationComposition_naturality_right

#lint only unusedArguments in MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ObjectUnitInsertion
