/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Internal.FunctorCategoryGrp
public import Mathlib.GroupTheory.Perm.Sign

/-!
Direct consumers of both sides of the pointwise group equivalence, including
its unit and counit inverses. A nonconstant diagram has signs at one object
and permutations at the other; internalizing a nonidentity transformation
squares signs, rather than silently retaining the identity transformation.
-/

open CategoryTheory MonoidalCategory MonObj

noncomputable section

namespace FunctorCategoryGrpTest

universe v u v' u' w

section General

variable {J : Type u} [Category.{v} J] {D : Type u'} [Category.{v'} D]
  [CartesianMonoidalCategory D]

open Monoidal.GrpFunctorCategoryEquivalence

example (A : Grp (J ⥤ D)) (j : J) : (functorObjObj A.X j).X = A.X.obj j := rfl

example (A : Grp (J ⥤ D)) (j : J) :
    ι[(functorObjObj A.X j).X] = ι[A.X].app j := rfl

example (F : J ⥤ Grp D) : (inverseObj F).X = F ⋙ Grp.forget D := rfl

example {A B : Grp (J ⥤ D)} (f : A ⟶ B) (j : J) :
    ((functor.map f).app j).hom.hom = f.hom.hom.app j := rfl

example {F G : J ⥤ Grp D} (α : F ⟶ G) (j : J) :
    (inverse.map α).hom.hom.app j = (α.app j).hom.hom := rfl

example (A : Grp (J ⥤ D)) (j : J) :
    (unitIso.hom.app A).hom.hom.app j = 𝟙 (A.X.obj j) := rfl

example (A : Grp (J ⥤ D)) (j : J) :
    (unitIso.inv.app A).hom.hom.app j = 𝟙 (A.X.obj j) := rfl

example (F : J ⥤ Grp D) (j : J) :
    ((counitIso.hom.app F).app j).hom.hom = 𝟙 (F.obj j).X := rfl

example (F : J ⥤ Grp D) (j : J) :
    ((counitIso.inv.app F).app j).hom.hom = 𝟙 (F.obj j).X := rfl

example (F : J ⥤ GrpCat.{w}) :
    ((Monoidal.grpCatFunctorInternalization J).functor.obj F).X = F ⋙ forget GrpCat := rfl

end General

private def groups : Discrete Bool ⥤ GrpCat :=
  Discrete.functor fun b ↦ if b then GrpCat.of (Equiv.Perm (Fin 3)) else GrpCat.of ℤˣ

private def squareSigns : ℤˣ →* ℤˣ where
  toFun a := a * a
  map_one' := one_mul _
  map_mul' a b := mul_mul_mul_comm a b a b

private def collapse : groups ⟶ groups :=
  Discrete.natTrans fun j ↦ by
    rcases j with ⟨b⟩
    cases b
    · exact GrpCat.ofHom squareSigns
    · exact 𝟙 _

private abbrev G := (Monoidal.grpCatFunctorInternalization (Discrete Bool)).functor.obj groups
private abbrev collapseInternal :=
  (Monoidal.grpCatFunctorInternalization (Discrete Bool)).functor.map collapse

example : collapseInternal.hom.hom.app ⟨false⟩ (-1 : ℤˣ) = (1 : ℤˣ) := by
  change squareSigns (-1) = 1
  decide

example : collapseInternal.hom.hom.app ⟨true⟩ (Equiv.swap (0 : Fin 3) 1) =
    Equiv.swap 0 1 := rfl

example : collapseInternal ≠ 𝟙 G := by
  intro h
  have hv := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun f : G ⟶ G ↦ f.hom.hom) h) ⟨false⟩) (-1 : ℤˣ)
  change squareSigns (-1) = (-1 : ℤˣ) at hv
  exact absurd hv (by decide)

end FunctorCategoryGrpTest
