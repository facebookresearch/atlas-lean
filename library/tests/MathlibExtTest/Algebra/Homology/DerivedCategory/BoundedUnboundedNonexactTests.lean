/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedUnboundedExtOne
public import MathlibExt.Algebra.Category.ModuleCat.RegularElementExt
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# A non-exact integral Hom functor through the derived comparison

The source of Hom is the principal integer right quotient defined by
multiplication by two. The coefficient is the regular integral module in degree
zero. The two free regular modules in its projective presentation compute first
Ext as the cokernel of multiplication by two on the coefficient. The class of
one has value one under the reduction-modulo-two reader, so it is nonzero.

This same class proves that the coefficient is not injective and that the Hom
functor does not preserve epimorphisms. The bounded and unbounded derived
readers use an actual injective resolution of the coefficient. Their computing
units are used on that resolution, while the termwise unit at the original
degree-zero coefficient is proved noninvertible.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.BoundedUnboundedNonexact

private abbrev C := ModuleCat.{0} ℤᵐᵒᵖ
private abbrev D := AddCommGrpCat.{0}
private abbrev A : C := ModuleCat.RegularElement.rightRegular.{0, 0} ℤ

private theorem two_regular : IsLeftRegular (2 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h

private abbrev X : C := ModuleCat.RegularElement.quotient.{0, 0} ℤ 2
private abbrev F : C ⥤ D := BoundedUnboundedExtOne.homFunctor X

private instance derivedC : HasDerivedCategory.{1} C := HasDerivedCategory.standard C
private instance derivedD : HasDerivedCategory.{1} D := HasDerivedCategory.standard D

private def integralOne : A := ULift.up (MulOpposite.op (1 : ℤ))

private def modTwo : A →+ ZMod 2 where
  toFun m := (m.down.unop : ZMod 2)
  map_zero' := rfl
  map_add' x y := by
    change ((x.down.unop + y.down.unop : ℤ) : ZMod 2) =
      (x.down.unop : ZMod 2) + (y.down.unop : ZMod 2)
    exact Int.cast_add _ _

private abbrev action : AddCommGrpCat.of A ⟶ AddCommGrpCat.of A :=
  AddCommGrpCat.ofHom (ModuleCat.RegularElement.coefficientRightAction ℤ 2 A)

private def modTwoMap : AddCommGrpCat.of A ⟶ AddCommGrpCat.of (ZMod 2) :=
  AddCommGrpCat.ofHom modTwo

private theorem modTwoMap_condition : action ≫ modTwoMap = 0 := by
  apply AddCommGrpCat.ext
  intro m
  change ((m.down.unop * 2 : ℤ) : ZMod 2) = 0
  have htwo : (2 : ZMod 2) = 0 := by decide
  rw [Int.cast_mul, Int.cast_two, htwo, mul_zero]

private def cokernelReader :
    ModuleCat.RegularElement.coefficientRightCokernel ℤ 2 A ⟶
      AddCommGrpCat.of (ZMod 2) :=
  cokernel.desc action modTwoMap modTwoMap_condition

private def positiveClass : Abelian.Ext.{0} X A 1 :=
  ModuleCat.RegularElement.quotientExtOneClass ℤ A 2 two_regular integralOne

private def extReader : AddCommGrpCat.of (Abelian.Ext.{0} X A 1) ⟶
    AddCommGrpCat.of (ZMod 2) :=
  (ModuleCat.RegularElement.quotientExtOneIso ℤ A 2 two_regular).hom ≫ cokernelReader

private theorem ext_one_value : extReader.hom positiveClass = (1 : ZMod 2) := by
  change cokernelReader.hom
    ((ModuleCat.RegularElement.quotientExtOneIso ℤ A 2 two_regular).hom.hom
      positiveClass) = 1
  dsimp only [positiveClass]
  rw [ModuleCat.RegularElement.quotientExtOneIso_class]
  have h := ConcreteCategory.congr_hom
    (cokernel.π_desc action modTwoMap modTwoMap_condition) integralOne
  change cokernelReader.hom ((cokernel.π action).hom integralOne) =
    modTwo integralOne at h
  exact h.trans (by
    change ((1 : ℤ) : ZMod 2) = 1
    exact Int.cast_one)

private theorem positiveClass_ne_zero : positiveClass ≠ 0 := by
  intro h
  have hv := congrArg extReader.hom h
  rw [ext_one_value, map_zero] at hv
  norm_num at hv

private theorem coefficient_not_injective : ¬ Injective A := by
  intro h
  letI : Injective A := h
  exact positiveClass_ne_zero (Abelian.Ext.eq_zero_of_injective positiveClass)

private theorem quotient_not_projective : ¬ Projective X := by
  intro h
  letI : Projective X := h
  exact positiveClass_ne_zero (Abelian.Ext.eq_zero_of_projective positiveClass)

private theorem hom_not_preserves_epimorphisms : ¬ F.PreservesEpimorphisms := by
  intro h
  letI : F.PreservesEpimorphisms := h
  letI : Projective X :=
    { factors := fun {E Z} f q _ => by
        haveI : Epi (F.map q) := inferInstance
        obtain ⟨g, hg⟩ :=
          ((AddCommGrpCat.epi_iff_surjective (F.map q)).mp inferInstance) (f : F.obj Z)
        exact ⟨(g : X ⟶ E), hg⟩ }
  exact quotient_not_projective inferInstance

private abbrev P := BoundedUnboundedExtOne.single A
private abbrev R := injectiveResolution A
private abbrev I := BoundedUnboundedExtOne.model R
private abbrev q := BoundedUnboundedExtOne.augmentation R

private theorem source_not_termwise_injective : ¬ (∀ n : ℤ, Injective (P.obj.X n)) := by
  intro h
  letI : Injective (P.obj.X 0) := h 0
  have hA : Injective A :=
    Injective.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A)
      (show Injective (((CochainComplex.singleFunctor C 0).obj A).X 0) from h 0)
  exact coefficient_not_injective hA

private def replacements (K : CochainComplex C ℤ) :=
  CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian (C := C) K

private abbrev T := F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh
private abbrev RF := T.totalRightDerived DerivedCategory.Qh
  (HomotopyCategory.quasiIso C (.up ℤ))
private abbrev α := T.totalRightDerivedUnit DerivedCategory.Qh
  (HomotopyCategory.quasiIso C (.up ℤ))
private abbrev H := DerivedCategory.homologyFunctor D (1 : ℤ)
private def comparison := F.rightDerivedFunctorPlusUnboundedIso replacements RF α

private def boundedClass := BoundedUnboundedExtOne.boundedClass X R positiveClass
private def unboundedClass :=
  BoundedUnboundedExtOne.unboundedClass X replacements RF α R positiveClass

private def boundedReader := (BoundedUnboundedExtOne.boundedIso X R).hom ≫ extReader
private def unboundedReader :=
  (BoundedUnboundedExtOne.unboundedIso X replacements RF α R).hom ≫ extReader

private theorem bounded_class_value : boundedReader.hom boundedClass = (1 : ZMod 2) := by
  have hi := ConcreteCategory.congr_hom
    (BoundedUnboundedExtOne.boundedIso X R).inv_hom_id positiveClass
  change (BoundedUnboundedExtOne.boundedIso X R).hom.hom
    ((BoundedUnboundedExtOne.boundedIso X R).inv.hom positiveClass) = positiveClass at hi
  change extReader.hom
    ((BoundedUnboundedExtOne.boundedIso X R).hom.hom
      ((BoundedUnboundedExtOne.boundedIso X R).inv.hom positiveClass)) = 1
  exact (congrArg extReader.hom hi).trans ext_one_value

private theorem unbounded_class_value : unboundedReader.hom unboundedClass = (1 : ZMod 2) := by
  have hi := ConcreteCategory.congr_hom
    (BoundedUnboundedExtOne.unboundedIso X replacements RF α R).inv_hom_id positiveClass
  change (BoundedUnboundedExtOne.unboundedIso X replacements RF α R).hom.hom
    ((BoundedUnboundedExtOne.unboundedIso X replacements RF α R).inv.hom positiveClass) =
      positiveClass at hi
  change extReader.hom
    ((BoundedUnboundedExtOne.unboundedIso X replacements RF α R).hom.hom
      ((BoundedUnboundedExtOne.unboundedIso X replacements RF α R).inv.hom positiveClass)) = 1
  exact (congrArg extReader.hom hi).trans ext_one_value

private theorem comparison_class :
    (H.map (comparison.hom.app (DerivedCategory.Plus.Q.obj P))).hom boundedClass =
      unboundedClass :=
  BoundedUnboundedExtOne.comparison_class X replacements RF α R positiveClass

example : F.Additive := inferInstance

example : ¬ F.PreservesEpimorphisms := hom_not_preserves_epimorphisms

example : ¬ Injective A := coefficient_not_injective

example : ¬ (∀ n : ℤ, Injective (P.obj.X n)) := source_not_termwise_injective

example : QuasiIso q.hom := inferInstance

example : I.obj.IsKInjective := inferInstance

example : extReader.hom positiveClass = (1 : ZMod 2) := ext_one_value

example : positiveClass ≠ 0 := positiveClass_ne_zero

example : boundedReader.hom boundedClass = (1 : ZMod 2) := bounded_class_value

example : unboundedReader.hom unboundedClass = (1 : ZMod 2) := unbounded_class_value

example : (H.map (comparison.hom.app (DerivedCategory.Plus.Q.obj P))).hom boundedClass =
    unboundedClass := comparison_class

example : unboundedReader.hom
    ((H.map (comparison.hom.app (DerivedCategory.Plus.Q.obj P))).hom boundedClass) =
      (1 : ZMod 2) := by
  rw [comparison_class]
  exact unbounded_class_value

example : boundedClass ≠ 0 := by
  intro h
  have hv := congrArg boundedReader.hom h
  rw [bounded_class_value, map_zero] at hv
  norm_num at hv

example : unboundedClass ≠ 0 := by
  intro h
  have hv := congrArg unboundedReader.hom h
  rw [unbounded_class_value, map_zero] at hv
  norm_num at hv

example : ¬ IsIso (F.rightDerivedFunctorPlusUnit.app P) :=
  BoundedUnboundedExtOne.not_isIso_boundedUnit_of_ext_one_ne_zero X R
    positiveClass positiveClass_ne_zero

end MathlibExtTest.BoundedUnboundedNonexact
