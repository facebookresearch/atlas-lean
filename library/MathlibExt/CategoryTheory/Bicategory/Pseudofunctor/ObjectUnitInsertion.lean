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

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Whiskering

/-!
# Naturality of insertion by a given bicategorical unit

The raw insertion pasting uses the given adjoint-equivalence unit.
Its naturality in each variable follows by composing the actual
precomposition and postcomposition natural isomorphisms. All four
raw pasting factors, including the original unit, are retained.
-/

@[expose] public section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.Pseudofunctor

open Category Bicategory

universe uB vB wB

variable {B : Type uB} [Bicategory.{wB, vB} B] {x y z t : B}

/-- Inserting the given object unit separates the actual composable arrows. -/
def objectUnitInsertion (E : y ≌ t) (f : x ⟶ y) (g : y ⟶ z) :
    f ≫ g ≅ (f ≫ E.hom) ≫ (E.inv ≫ g) :=
  whiskerLeftIso f (λ_ g).symm ≪≫
    whiskerLeftIso f (whiskerRightIso E.unit g) ≪≫
    whiskerLeftIso f (α_ E.hom E.inv g) ≪≫
      (α_ f E.hom (E.inv ≫ g)).symm

/-- The insertion is a whole native natural Iso in its first arrow variable. -/
def objectUnitInsertionLeftNatIso (E : y ≌ t) (g : y ⟶ z) :
    postcomp x g ≅ postcomp x E.hom ⋙ postcomp x (E.inv ≫ g) :=
  (postcomposing x y z).mapIso (λ_ g).symm ≪≫
    (postcomposing x y z).mapIso (whiskerRightIso E.unit g) ≪≫
    (postcomposing x y z).mapIso (α_ E.hom E.inv g) ≪≫
      (associatorNatIsoLeft x E.hom (E.inv ≫ g)).symm

/-- The same insertion is a whole native natural Iso in its second arrow variable. -/
def objectUnitInsertionRightNatIso (E : y ≌ t) (f : x ⟶ y) :
    precomp z f ≅ precomp z E.inv ⋙ precomp z (f ≫ E.hom) :=
  (Functor.leftUnitor (precomp z f)).symm ≪≫
    Functor.isoWhiskerRight (leftUnitorNatIso y z).symm (precomp z f) ≪≫
    Functor.isoWhiskerRight ((precomposing y y z).mapIso E.unit) (precomp z f) ≪≫
    Functor.isoWhiskerRight (associatorNatIsoRight E.hom E.inv z) (precomp z f) ≪≫
    Functor.associator (precomp z E.inv) (precomp z E.hom) (precomp z f) ≪≫
      Functor.isoWhiskerLeft (precomp z E.inv) (associatorNatIsoRight f E.hom z).symm

/-- Its first-variable native component is precisely the complete original raw insertion Iso. -/
@[simp] theorem objectUnitInsertionLeftNatIso_app (E : y ≌ t) (f : x ⟶ y) (g : y ⟶ z) :
    (objectUnitInsertionLeftNatIso E g).app f = objectUnitInsertion E f g := by
  apply Iso.ext
  rfl

/-- The second-variable native component retains that same whole raw insertion. -/
@[simp] theorem objectUnitInsertionRightNatIso_app (E : y ≌ t) (f : x ⟶ y) (g : y ⟶ z) :
    (objectUnitInsertionRightNatIso E f).app g = objectUnitInsertion E f g := by
  apply Iso.ext
  dsimp [objectUnitInsertionRightNatIso, objectUnitInsertion, Functor.isoWhiskerRight,
    Functor.isoWhiskerLeft, Functor.associator, Functor.leftUnitor, precomp, precomposing,
    associatorNatIsoRight, leftUnitorNatIso, NatIso.ofComponents, Functor.mapIso,
    Functor.whiskeringRight, Functor.whiskeringLeft]
  all_goals simp only [Category.id_comp, Category.comp_id, whiskerLeft_id] <;> rfl

/-- Naturality in the first variable follows from the actual native postcomposition Iso. -/
theorem objectUnitInsertion_naturality_left (E : y ≌ t) {f f' : x ⟶ y}
    (η : f ⟶ f') (g : y ⟶ z) :
    η ▷ g ≫ (objectUnitInsertion E f' g).hom =
      (objectUnitInsertion E f g).hom ≫ (η ▷ E.hom) ▷ (E.inv ≫ g) := by
  have h := (objectUnitInsertionLeftNatIso E g).hom.naturality η
  change η ▷ g ≫ ((objectUnitInsertionLeftNatIso E g).app f').hom =
    ((objectUnitInsertionLeftNatIso E g).app f).hom ≫ (η ▷ E.hom) ▷ (E.inv ≫ g) at h
  simpa only [Functor.comp_obj, postcomp_obj, objectUnitInsertionLeftNatIso_app] using h

/-- Naturality in the second variable uses the genuine unit map and its full native whiskering. -/
theorem objectUnitInsertion_naturality_right (E : y ≌ t) (f : x ⟶ y)
    {g g' : y ⟶ z} (η : g ⟶ g') :
    f ◁ η ≫ (objectUnitInsertion E f g').hom =
      (objectUnitInsertion E f g).hom ≫ (f ≫ E.hom) ◁ (E.inv ◁ η) := by
  have h := (objectUnitInsertionRightNatIso E f).hom.naturality η
  change f ◁ η ≫ ((objectUnitInsertionRightNatIso E f).app g').hom =
    ((objectUnitInsertionRightNatIso E f).app g).hom ≫ (f ≫ E.hom) ◁ (E.inv ◁ η) at h
  simpa only [Functor.comp_obj, precomp_obj, objectUnitInsertionRightNatIso_app] using h

variable {x₁ y₁ z₁ : B}

/-- The whole object-conjugation compositor retains its three actual weak pasting factors. -/
def conjugationComposition (I : x ≌ x₁) (J : y ≌ y₁) (K : z ≌ z₁)
    (f : x ⟶ y) (g : y ⟶ z) :
    I.inv ≫ ((f ≫ g) ≫ K.hom) ≅
      (I.inv ≫ (f ≫ J.hom)) ≫ (J.inv ≫ (g ≫ K.hom)) :=
  whiskerLeftIso I.inv (α_ f g K.hom) ≪≫
    whiskerLeftIso I.inv (objectUnitInsertion J f (g ≫ K.hom)) ≪≫
      (α_ I.inv (f ≫ J.hom) (J.inv ≫ (g ≫ K.hom))).symm

/-- Its first-variable naturality is the composite of the actual postcomposition and unit-insertion Isos. -/
def conjugationCompositionLeftNatIso (I : x ≌ x₁) (J : y ≌ y₁) (K : z ≌ z₁)
    (g : y ⟶ z) :
    postcomp x g ⋙ postcomp x K.hom ⋙ precomp z₁ I.inv ≅
      postcomp x J.hom ⋙ precomp y₁ I.inv ⋙ postcomp x₁ (J.inv ≫ (g ≫ K.hom)) :=
  Functor.isoWhiskerRight (associatorNatIsoLeft x g K.hom) (precomp z₁ I.inv) ≪≫
    Functor.isoWhiskerRight (objectUnitInsertionLeftNatIso J (g ≫ K.hom)) (precomp z₁ I.inv) ≪≫
      Functor.isoWhiskerLeft (postcomp x J.hom)
        (associatorNatIsoMiddle I.inv (J.inv ≫ (g ≫ K.hom))).symm

/-- Its second-variable naturality keeps the same original unit and all source and target insertion arrows. -/
def conjugationCompositionRightNatIso (I : x ≌ x₁) (J : y ≌ y₁) (K : z ≌ z₁)
    (f : x ⟶ y) :
    precomp z f ⋙ postcomp x K.hom ⋙ precomp z₁ I.inv ≅
      postcomp y K.hom ⋙ precomp z₁ J.inv ⋙ precomp z₁ (I.inv ≫ (f ≫ J.hom)) :=
  Functor.isoWhiskerRight (associatorNatIsoMiddle f K.hom) (precomp z₁ I.inv) ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft (postcomp y K.hom) (objectUnitInsertionRightNatIso J f))
      (precomp z₁ I.inv) ≪≫
    Functor.isoWhiskerLeft (postcomp y K.hom ⋙ precomp z₁ J.inv)
      (associatorNatIsoRight I.inv (f ≫ J.hom) z₁).symm

/-- Every first-variable component is the complete original conjugation compositor. -/
@[simp] theorem conjugationCompositionLeftNatIso_app
    (I : x ≌ x₁) (J : y ≌ y₁) (K : z ≌ z₁) (f : x ⟶ y) (g : y ⟶ z) :
    (conjugationCompositionLeftNatIso I J K g).app f = conjugationComposition I J K f g := by
  apply Iso.ext
  dsimp [conjugationCompositionLeftNatIso, conjugationComposition, objectUnitInsertionLeftNatIso,
    objectUnitInsertion, Functor.isoWhiskerRight, Functor.isoWhiskerLeft, postcomp, postcomposing,
    precomp, associatorNatIsoLeft, associatorNatIsoMiddle, NatIso.ofComponents, Functor.mapIso,
    Functor.whiskeringRight, Functor.whiskeringLeft]
  all_goals rfl

/-- Every second-variable component retains that same whole original compositor. -/
@[simp] theorem conjugationCompositionRightNatIso_app
    (I : x ≌ x₁) (J : y ≌ y₁) (K : z ≌ z₁) (f : x ⟶ y) (g : y ⟶ z) :
    (conjugationCompositionRightNatIso I J K f).app g = conjugationComposition I J K f g := by
  apply Iso.ext
  dsimp [conjugationCompositionRightNatIso, conjugationComposition, objectUnitInsertionRightNatIso,
    objectUnitInsertion, Functor.isoWhiskerRight, Functor.isoWhiskerLeft, Functor.associator,
    Functor.leftUnitor, postcomp, precomp, precomposing, associatorNatIsoRight,
    associatorNatIsoMiddle, leftUnitorNatIso, NatIso.ofComponents, Functor.mapIso,
    Functor.whiskeringRight, Functor.whiskeringLeft]
  all_goals simp only [Category.id_comp, Category.comp_id, whiskerLeft_id] <;> rfl

/-- Naturality in the first original arrow retains both actual endpoint insertion whiskers. -/
theorem conjugationComposition_naturality_left
    (I : x ≌ x₁) (J : y ≌ y₁) (K : z ≌ z₁) {f f' : x ⟶ y}
    (η : f ⟶ f') (g : y ⟶ z) :
    I.inv ◁ ((η ▷ g) ▷ K.hom) ≫ (conjugationComposition I J K f' g).hom =
      (conjugationComposition I J K f g).hom ≫
        (I.inv ◁ (η ▷ J.hom)) ▷ (J.inv ≫ (g ≫ K.hom)) := by
  have h := (conjugationCompositionLeftNatIso I J K g).hom.naturality η
  change I.inv ◁ ((η ▷ g) ▷ K.hom) ≫
      ((conjugationCompositionLeftNatIso I J K g).app f').hom =
    ((conjugationCompositionLeftNatIso I J K g).app f).hom ≫
      (I.inv ◁ (η ▷ J.hom)) ▷ (J.inv ≫ (g ≫ K.hom)) at h
  simpa only [Functor.comp_obj, postcomp_obj, precomp_obj,
    conjugationCompositionLeftNatIso_app] using h

/-- Naturality in the other original arrow uses the same complete selected middle unit. -/
theorem conjugationComposition_naturality_right
    (I : x ≌ x₁) (J : y ≌ y₁) (K : z ≌ z₁) (f : x ⟶ y)
    {g g' : y ⟶ z} (η : g ⟶ g') :
    I.inv ◁ ((f ◁ η) ▷ K.hom) ≫ (conjugationComposition I J K f g').hom =
      (conjugationComposition I J K f g).hom ≫
        (I.inv ≫ (f ≫ J.hom)) ◁ (J.inv ◁ (η ▷ K.hom)) := by
  have h := (conjugationCompositionRightNatIso I J K f).hom.naturality η
  change I.inv ◁ ((f ◁ η) ▷ K.hom) ≫
      ((conjugationCompositionRightNatIso I J K f).app g').hom =
    ((conjugationCompositionRightNatIso I J K f).app g).hom ≫
      (I.inv ≫ (f ≫ J.hom)) ◁ (J.inv ◁ (η ▷ K.hom)) at h
  simpa only [Functor.comp_obj, postcomp_obj, precomp_obj,
    conjugationCompositionRightNatIso_app] using h

end CategoryTheory.Pseudofunctor
