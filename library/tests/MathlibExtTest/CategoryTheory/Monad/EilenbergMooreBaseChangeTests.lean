/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Monad.EilenbergMooreAdjointTriple
import MathlibExt.CategoryTheory.Monad.KleisliEilenbergMoore
import Mathlib.CategoryTheory.Functor.Const
import Mathlib.CategoryTheory.Monad.Types

/-!
Consumers constructing base-change data from primitive equations. Identity monads allow
arbitrary independently sized categories and carrier transformations. The `Option` example
uses a genuine universe-changing comparison between `Option (ULift X)` and `ULift (Option X)`.
-/

open CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃ w u

noncomputable section

namespace CategoryTheory.Monad

section IndependentCategories

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {E : Type u₃} [Category.{v₃} E]

private def identityMonadBaseChange (F : C ⥤ D) :
    StrongEMBaseChange (Monad.id C) (Monad.id D) F where
  comparison := (Functor.rightUnitor F ≪≫ (Functor.leftUnitor F).symm).hom
  unit_app := by simp [Monad.id]
  multiplication_app := by simp [Monad.id]
  comparison_isIso := (Functor.rightUnitor F ≪≫ (Functor.leftUnitor F).symm).isIso_hom

private def identityMonadTwoCell {F₁ F₂ : C ⥤ D} (α : F₁ ⟶ F₂) :
    EMBaseChange.TwoCell (identityMonadBaseChange F₁).toEMBaseChange
      (identityMonadBaseChange F₂).toEMBaseChange where
  carrier := α
  compatibility_app := by
    simp [identityMonadBaseChange, Monad.id]

-- The carrier transformation need not be invertible.
example {F₁ F₂ : C ⥤ D} (α : F₁ ⟶ F₂) :
    (identityMonadBaseChange F₁).lift ⟶ (identityMonadBaseChange F₂).lift :=
  (identityMonadTwoCell α).lift

example {F₁ F₂ : C ⥤ D} (α : F₁ ⟶ F₂) :
    (identityMonadBaseChange F₁).kleisliFunctor ⟶
      (identityMonadBaseChange F₂).kleisliFunctor :=
  StrongEMBaseChange.kleisliNatTrans _ _ (identityMonadTwoCell α)

-- Forward compatibility alone determines both algebra-isomorphism components.
example {F₁ F₂ : C ⥤ D} (e : F₁ ≅ F₂) (A : (Monad.id C).Algebra) :
    ((EMBaseChange.TwoCell.liftIso e (identityMonadTwoCell e.hom).compatibility_app).hom.app
      A).f = e.hom.app A.A := rfl

example {F₁ F₂ : C ⥤ D} (e : F₁ ≅ F₂) (A : (Monad.id C).Algebra) :
    (Monad.id D).forget.map
      ((EMBaseChange.TwoCell.liftIso e (identityMonadTwoCell e.hom).compatibility_app).inv.app
        A) = e.inv.app A.A := rfl

-- The inverse Kleisli component is the pure image of the inverse carrier map.
example {F₁ F₂ : C ⥤ D} (e : F₁ ≅ F₂) (X : Kleisli (Monad.id C)) :
    (StrongEMBaseChange.kleisliNatIso (identityMonadBaseChange F₁)
      (identityMonadBaseChange F₂) e (identityMonadTwoCell e.hom).compatibility_app).hom.app X =
        (Kleisli.Adjunction.toKleisli (Monad.id D)).map (e.hom.app X.of) := rfl

example {F₁ F₂ : C ⥤ D} (e : F₁ ≅ F₂) (X : Kleisli (Monad.id C)) :
    (StrongEMBaseChange.kleisliNatIso (identityMonadBaseChange F₁)
      (identityMonadBaseChange F₂) e (identityMonadTwoCell e.hom).compatibility_app).inv.app X =
        (Kleisli.Adjunction.toKleisli (Monad.id D)).map (e.inv.app X.of) := rfl

-- Horizontal composition is available across a third independent category.
example {F₁ F₂ : C ⥤ D} {G₁ G₂ : D ⥤ E} (α : F₁ ⟶ F₂) (β : G₁ ⟶ G₂) :
    ((identityMonadBaseChange F₁).toEMBaseChange.comp
      (identityMonadBaseChange G₁).toEMBaseChange).lift ⟶
    ((identityMonadBaseChange F₂).toEMBaseChange.comp
      (identityMonadBaseChange G₂).toEMBaseChange).lift :=
  ((identityMonadTwoCell α).hcomp (identityMonadTwoCell β)).lift

private def identityMonadTriple {L : C ⥤ D} {M : D ⥤ C} {R : C ⥤ D}
    (t : Adjunction.Triple L M R) : EMAdjointTriple (Monad.id C) (Monad.id D) L M R where
  adjunctions := t
  leftComparison := (identityMonadBaseChange L).toEMBaseChange
  middleComparison := (identityMonadBaseChange M).toEMBaseChange
  rightComparison := (identityMonadBaseChange R).toEMBaseChange
  leftUnitCompatibility := by
    simp [identityMonadBaseChange,
      EMBaseChange.comp, EMBaseChange.id, Monad.id]
  leftCounitCompatibility := by
    simp [identityMonadBaseChange,
      EMBaseChange.comp, EMBaseChange.id, Monad.id]
  rightUnitCompatibility := by
    simp [identityMonadBaseChange,
      EMBaseChange.comp, EMBaseChange.id, Monad.id]
  rightCounitCompatibility := by
    simp [identityMonadBaseChange,
      EMBaseChange.comp, EMBaseChange.id, Monad.id]

example {L : C ⥤ D} {M : D ⥤ C} {R : C ⥤ D} (t : Adjunction.Triple L M R) :
    Adjunction.Triple (identityMonadBaseChange L).lift (identityMonadBaseChange M).lift
      (identityMonadBaseChange R).lift :=
  (identityMonadTriple t).lift

-- The lifted unit and counit recover the supplied carrier maps.
example {L : C ⥤ D} {M : D ⥤ C} {R : C ⥤ D} (t : Adjunction.Triple L M R)
    (A : (Monad.id C).Algebra) :
    ((identityMonadTriple t).lift.adj₁.unit.app A).f = t.adj₁.unit.app A.A := by
  change (𝟙 A.A ≫ t.adj₁.unit.app A.A ≫ 𝟙 (M.obj (L.obj A.A))) = t.adj₁.unit.app A.A
  exact (Category.id_comp _).trans (Category.comp_id _)

example {L : C ⥤ D} {M : D ⥤ C} {R : C ⥤ D} (t : Adjunction.Triple L M R)
    (A : (Monad.id D).Algebra) :
    ((identityMonadTriple t).lift.adj₁.counit.app A).f = t.adj₁.counit.app A.A := by
  change (𝟙 (L.obj (M.obj A.A)) ≫ t.adj₁.counit.app A.A ≫ 𝟙 A.A) = t.adj₁.counit.app A.A
  exact (Category.id_comp _).trans (Category.comp_id _)

end IndependentCategories

section ConcreteCoherence

private def boolCarrier : Type ⥤ Type := (Functor.const (Type)).obj Bool

private def boolFlip : boolCarrier ⟶ boolCarrier :=
  (Functor.const (Type)).map (↾(fun value => !value))

private def boolForceTrue : boolCarrier ⟶ boolCarrier :=
  (Functor.const (Type)).map (↾(fun _ => true))

private def boolAlgebra : (Monad.id (Type)).Algebra := (Monad.id (Type)).free.obj Bool

private def boolKleisli : Kleisli (Monad.id (Type)) := Kleisli.mk _ Bool

-- A constant carrier sends a noninjective algebra map to identity on its Bool carrier.
example : Function.Injective
    (((identityMonadBaseChange boolCarrier).toEMBaseChange.lift ⋙ (Monad.id (Type)).forget).map
      ((Monad.id (Type)).free.map (↾(fun _ : Bool => true)))) := by
  rw [EMBaseChange.lift_comp_forget]
  exact fun _ _ equality => equality

-- The identity law fixes each value of the two-element carrier.
example (value : Bool) :
    ((EMBaseChange.TwoCell.id
      (identityMonadBaseChange boolCarrier).toEMBaseChange).lift.app
        boolAlgebra).f value = value := by
  rw [EMBaseChange.TwoCell.lift_id]
  rfl

-- Flip followed by force-true differs from the reverse order.
example :
    (((identityMonadTwoCell boolFlip).comp
      (identityMonadTwoCell boolForceTrue)).lift.app boolAlgebra).f true = true := by
  rw [EMBaseChange.TwoCell.lift_comp]
  rfl

-- Horizontal lifting preserves both the flip and the carrier-changing `some` map.
example :
    (((identityMonadTwoCell boolFlip).hcomp
      (identityMonadTwoCell (ofTypeMonad Option).η)).lift.app boolAlgebra).f true = some false := by
  rw [EMBaseChange.TwoCell.lift_hcomp, NatTrans.comp_app, NatTrans.comp_app,
    NatTrans.hcomp_app]
  rfl

example (value : Bool) :
    ((StrongEMBaseChange.kleisliNatTrans (identityMonadBaseChange boolCarrier)
      (identityMonadBaseChange boolCarrier)
      (EMBaseChange.TwoCell.id (identityMonadBaseChange boolCarrier).toEMBaseChange)).app
        boolKleisli).of value = value := by
  rw [StrongEMBaseChange.kleisliNatTrans_id]
  rfl

example :
    ((StrongEMBaseChange.kleisliNatTrans (identityMonadBaseChange boolCarrier)
      (identityMonadBaseChange boolCarrier)
      ((identityMonadTwoCell boolFlip).comp (identityMonadTwoCell boolForceTrue))).app
        boolKleisli).of true = true := by
  rw [StrongEMBaseChange.kleisliNatTrans_comp]
  rfl

example :
    (((StrongEMBaseChange.kleisliFunctorCompIso (identityMonadBaseChange boolCarrier)
      (identityMonadBaseChange (𝟭 (Type)))).hom ≫
        (StrongEMBaseChange.kleisliNatTrans (identityMonadBaseChange boolCarrier)
          (identityMonadBaseChange boolCarrier) (identityMonadTwoCell boolFlip) ◫
            StrongEMBaseChange.kleisliNatTrans (identityMonadBaseChange (𝟭 (Type)))
              (identityMonadBaseChange (ofTypeMonad Option).toFunctor)
              (identityMonadTwoCell (ofTypeMonad Option).η)) ≫
        (StrongEMBaseChange.kleisliFunctorCompIso (identityMonadBaseChange boolCarrier)
          (identityMonadBaseChange (ofTypeMonad Option).toFunctor)).inv).app
            boolKleisli).of true = some false := by
  rw [← StrongEMBaseChange.kleisliNatTrans_hcomp]
  change ((boolFlip ◫ (ofTypeMonad Option).η).app Bool ≫ 𝟙 (Option Bool)) true = some false
  rw [NatTrans.hcomp_app]
  rfl

-- Free-algebra comparison naturality applies to a noninvertible carrier transformation.
example :
    (((Functor.whiskerRight
      (StrongEMBaseChange.kleisliNatTrans (identityMonadBaseChange boolCarrier)
        (identityMonadBaseChange boolCarrier) (identityMonadTwoCell boolForceTrue))
      (kleisliToFreeAlgebra (Monad.id (Type)))) ≫
        (identityMonadBaseChange boolCarrier).kleisliToFreeAlgebraIso.hom).app
          boolKleisli).f false = true := by
  rw [StrongEMBaseChange.kleisliToFreeAlgebraIso_naturality]
  rfl

-- The identity comparison fixes both successful and failed Option values.
example (value : Option Bool) :
    (((StrongEMBaseChange.id (ofTypeMonad Option)).kleisliToFreeAlgebraIso.hom ≫
      Functor.whiskerLeft (kleisliToFreeAlgebra (ofTypeMonad Option))
        (StrongEMBaseChange.liftIdIso (ofTypeMonad Option)).hom).app
          (Kleisli.mk (ofTypeMonad Option) Bool)).f value = value := by
  rw [StrongEMBaseChange.kleisliToFreeAlgebraIso_id]
  cases value <;> rfl

end ConcreteCoherence

section UniverseChangingOption

private def optionLiftComparison :
    uliftFunctor.{w, u} ⋙ (ofTypeMonad Option).toFunctor ≅
      (ofTypeMonad Option).toFunctor ⋙ uliftFunctor.{w, u} :=
  NatIso.ofComponents
    (fun X =>
      { hom := ↾(fun x => ULift.up (x.map ULift.down))
        inv := ↾(fun x => x.down.map ULift.up)
        hom_inv_id := by
          ext x
          cases x <;> rfl
        inv_hom_id := by
          ext x
          rcases x with ⟨x⟩
          cases x <;> rfl })
    (by
      intro X Y f
      ext x
      cases x <;> rfl)

private def optionLift :
    StrongEMBaseChange (ofTypeMonad Option) (ofTypeMonad Option) uliftFunctor.{w, u} where
  comparison := optionLiftComparison.hom
  unit_app := by
    intro X
    ext x
    rfl
  multiplication_app := by
    intro X
    ext x
    cases x with
    | none => rfl
    | some x => cases x <;> rfl
  comparison_isIso := optionLiftComparison.isIso_hom

private theorem optionLift_comparisonIso :
    optionLift.{w, u}.comparisonIso = optionLiftComparison.{w, u} := by
  apply Iso.ext
  rw [StrongEMBaseChange.comparisonIso_hom]
  rfl

-- The categorical inverse retains both `none` and the payload of `some`.
example {X : Type u} (value : Option X) :
    (inv optionLift.{w, u}.comparison).app X (ULift.up value) = value.map ULift.up := by
  rw [← StrongEMBaseChange.comparisonIso_inv, optionLift_comparisonIso]
  rfl

-- The left-adjoint comparison is pure identity, not the right-adjoint comparison.
example {X : Type u} (x : ULift.{w} X) :
    (optionLift.{w, u}.toKleisliIso.hom.app X).of x = some x := rfl

example {X : Type u} (x : ULift.{w} X) :
    (optionLift.{w, u}.toKleisliIso.inv.app X).of x = some x := rfl

-- Free-algebra transport crosses universes while retaining the failure case.
example (X : Type u) :
    (optionLift.{w, u}.freeIso.inv.app X).f (ULift.up (none : Option X)) = none := by
  change optionLift.{w, u}.comparisonIso.inv.app X (ULift.up (none : Option X)) = none
  rw [optionLift_comparisonIso]
  rfl

example {X : Type u} (x : X) :
    (optionLift.{w, u}.freeIso.hom.app X).f (some (ULift.up x)) = ULift.up (some x) :=
  rfl

-- Both directions of the free-algebra comparison are inverse on arbitrary inputs.
example {X : Type u} (x : Option (ULift.{w} X)) :
    (optionLift.{w, u}.freeIso.inv.app X).f
      ((optionLift.{w, u}.freeIso.hom.app X).f x) = x := by
  have h := optionLift.{w, u}.freeIso.hom_inv_id_app X
  exact congrArg (fun f => f.f x) h

private def failLift : Kleisli.mk (ofTypeMonad Option) PUnit ⟶
    Kleisli.mk (ofTypeMonad Option) Bool :=
  ⟨↾(fun _ => none)⟩

private def flipLift : Kleisli.mk (ofTypeMonad Option) Bool ⟶
    Kleisli.mk (ofTypeMonad Option) Bool :=
  ⟨↾(fun b => some (!b))⟩

-- Strong forgetting exposes the collapse of failure even after the universe change.
example : ¬ Function.Injective
    ((optionLift.{1, 0}.lift ⋙ (ofTypeMonad Option).forget).map
      ((kleisliToFreeAlgebra (ofTypeMonad Option)).map failLift)) := by
  rw [StrongEMBaseChange.lift_comp_forget]
  intro injective
  have impossible := injective (a₁ := ULift.up (some PUnit.unit)) (a₂ := ULift.up none) rfl
  have valueEquality := congrArg ULift.down impossible
  cases valueEquality

example : (optionLift.{1, 0}.kleisliFunctor.map failLift).of (ULift.up PUnit.unit) = none := by
  rw [StrongEMBaseChange.kleisliFunctor_map_of, optionLift_comparisonIso]
  rfl

example : (optionLift.{1, 0}.kleisliFunctor.map flipLift).of (ULift.up true) =
    some (ULift.up false) := by
  rw [StrongEMBaseChange.kleisliFunctor_map_of, optionLift_comparisonIso]
  rfl

-- The comparison to free algebras is natural for an effectful operation.
example :
    (optionLift.{1, 0}.kleisliFunctor ⋙ kleisliToFreeAlgebra (ofTypeMonad Option)).map flipLift ≫
        optionLift.{1, 0}.kleisliToFreeAlgebraIso.hom.app (Kleisli.mk (ofTypeMonad Option) Bool) =
      optionLift.{1, 0}.kleisliToFreeAlgebraIso.hom.app (Kleisli.mk (ofTypeMonad Option) Bool) ≫
        (kleisliToFreeAlgebra (ofTypeMonad Option) ⋙ optionLift.{1, 0}.lift).map flipLift :=
  optionLift.{1, 0}.kleisliToFreeAlgebraIso.hom.naturality flipLift

-- The inverse embedding comparison is the same payload-preserving carrier inverse.
example {X : Type u} (value : Option X) :
    (optionLift.{w, u}.kleisliToFreeAlgebraIso.inv.app (Kleisli.mk (ofTypeMonad Option) X)).f
      (ULift.up value) = value.map ULift.up := by
  rw [StrongEMBaseChange.kleisliToFreeAlgebraIso_inv_f, optionLift_comparisonIso]
  rfl

-- Two nonidentity universe-changing transports preserve the successful value and its wrappers.
example :
    ((((optionLift.{1, 0}.comp optionLift.{2, 1}).kleisliToFreeAlgebraIso.hom) ≫
      Functor.whiskerLeft (kleisliToFreeAlgebra (ofTypeMonad Option))
        (optionLift.{1, 0}.liftCompIso optionLift.{2, 1}).hom).app
          (Kleisli.mk (ofTypeMonad Option) Bool)).f (some (ULift.up (ULift.up true))) =
            ULift.up (ULift.up (some true)) := by
  rw [StrongEMBaseChange.kleisliToFreeAlgebraIso_comp]
  rfl

example :
    ((((optionLift.{1, 0}.comp optionLift.{2, 1}).kleisliToFreeAlgebraIso.hom) ≫
      Functor.whiskerLeft (kleisliToFreeAlgebra (ofTypeMonad Option))
        (optionLift.{1, 0}.liftCompIso optionLift.{2, 1}).hom).app
          (Kleisli.mk (ofTypeMonad Option) Bool)).f none = ULift.up (ULift.up none) := by
  rw [StrongEMBaseChange.kleisliToFreeAlgebraIso_comp]
  rfl

end UniverseChangingOption

end CategoryTheory.Monad
