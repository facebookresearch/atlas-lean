/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.CopointedEndofunctor
import Mathlib.CategoryTheory.Types.Basic

open CategoryTheory

namespace CopointedEndofunctorTests

universe u

private def unitTaggedFunctor : Type u ⥤ Type u where
  obj X := X × PUnit.{1}
  map f := ↾fun x ↦ (f x.1, x.2)
  map_id X := by apply ConcreteCategory.hom_ext; intro x; rfl
  map_comp f g := by apply ConcreteCategory.hom_ext; intro x; rfl

private def unitTagged : InvertiblyCopointedEndofunctor (Type u) where
  toFunctor := unitTaggedFunctor
  counitIso := NatIso.ofComponents (fun X ↦
    { hom := ↾Prod.fst
      inv := ↾fun x ↦ (x, PUnit.unit)
      hom_inv_id := by
        apply ConcreteCategory.hom_ext
        rintro ⟨x, ⟨⟩⟩
        rfl
      inv_hom_id := by apply ConcreteCategory.hom_ext; intro x; rfl }) (by intro X Y f; apply ConcreteCategory.hom_ext; intro x; rfl)

private def increment :
    Cokleisli.mk unitTagged.toComonad ℕ ⟶ Cokleisli.mk unitTagged.toComonad ℕ :=
  ⟨↾fun x ↦ x.1 + 1⟩

private def double :
    Cokleisli.mk unitTagged.toComonad ℕ ⟶ Cokleisli.mk unitTagged.toComonad ℕ :=
  ⟨↾fun x ↦ x.1 * 2⟩

-- The nonliteral identity deformation evaluates co-Kleisli composition correctly.
example (n : ℕ) :
    (unitTagged.cokleisliToBase.map (increment ≫ double)) n = (n + 1) * 2 := by
  rw [Functor.map_comp]
  rfl

private def boolTagged : CopointedEndofunctor (Type) where
  toFunctor :=
    { obj X := X × Bool
      map f := ↾fun x ↦ (f x.1, x.2)
      map_id X := by apply ConcreteCategory.hom_ext; intro x; rfl
      map_comp f g := by apply ConcreteCategory.hom_ext; intro x; rfl }
  counit :=
    { app X := ↾Prod.fst
      naturality := by intro X Y f; apply ConcreteCategory.hom_ext; intro x; rfl }

-- The tower map applies the counit inside the retained outer tag.
example (X : Type) (x : X) :
    (boolTagged.transition 1).app X ((x, false), true) = (x, true) := by
  rfl

-- The counit at the iterated object retains the inner tag instead.
example (X : Type) (x : X) :
    (boolTagged.counit.app (boolTagged.toFunctor.obj X)) ((x, false), true) =
      (x, false) := by
  rfl

private def boolCoalgebra (b : Bool) : boolTagged.Coalgebra where
  X := PUnit
  coaction := ↾fun x ↦ (x, b)
  counit_coaction := by apply ConcreteCategory.hom_ext; intro x; rfl

-- A copointed coalgebra retains genuine section data outside the invertible locus.
example : ¬ Nonempty (boolCoalgebra false ⟶ boolCoalgebra true) := by
  rintro ⟨f⟩
  have h := congrArg (fun k ↦ (k PUnit.unit).2) f.naturality
  change false = true at h
  cases h

private def emptyCounitIso : boolTagged.toFunctor.obj PEmpty ≅ PEmpty where
  hom := boolTagged.counit.app PEmpty
  inv := ↾fun x ↦ PEmpty.elim x
  hom_inv_id := by apply ConcreteCategory.hom_ext; intro x; exact PEmpty.elim x.1
  inv_hom_id := by apply ConcreteCategory.hom_ext; intro x; exact PEmpty.elim x

-- The same noninvertible deformation has a nonempty stable subcategory.
example : boolTagged.isCounitIso PEmpty := emptyCounitIso.isIso_hom

private def emptyLocusObject : boolTagged.InvertibleLocus :=
  ⟨PEmpty, emptyCounitIso.isIso_hom⟩

example : Nonempty boolTagged.InvertibleLocus :=
  ⟨emptyLocusObject⟩

private noncomputable abbrev stableBoolTagged :
    InvertiblyCopointedEndofunctor boolTagged.InvertibleLocus :=
  boolTagged.onInvertibleLocus

-- The restricted functor still applies the original Boolean-tag deformation.
example : (stableBoolTagged.toFunctor.obj emptyLocusObject).obj =
    boolTagged.toFunctor.obj PEmpty := by
  rfl

-- The Eilenberg--Moore equivalence uses the actual restricted locus object.
example : stableBoolTagged.eilenbergMooreEquivalence.functor.obj
    (stableBoolTagged.eilenbergMooreEquivalence.inverse.obj emptyLocusObject) =
      emptyLocusObject := by
  rfl

example : stableBoolTagged.eilenbergMooreEquivalence.functor.map
    (stableBoolTagged.eilenbergMooreEquivalence.inverse.map (𝟙 emptyLocusObject)) =
      𝟙 emptyLocusObject := by
  rfl

-- The co-Kleisli equivalence also returns to the same object and its identity map.
example : stableBoolTagged.cokleisliEquivalence.functor.obj
    (stableBoolTagged.cokleisliEquivalence.inverse.obj emptyLocusObject) =
      emptyLocusObject := by
  rfl

example : stableBoolTagged.cokleisliEquivalence.functor.map
    (stableBoolTagged.cokleisliEquivalence.inverse.map (𝟙 emptyLocusObject)) =
      𝟙 emptyLocusObject := by
  change stableBoolTagged.counitIso.inv.app emptyLocusObject ≫
    (stableBoolTagged.counitIso.hom.app emptyLocusObject ≫ 𝟙 emptyLocusObject) = _
  simpa only [Functor.id_obj] using
    stableBoolTagged.counitIso.inv_hom_id_app_assoc emptyLocusObject (𝟙 emptyLocusObject)

end CopointedEndofunctorTests
