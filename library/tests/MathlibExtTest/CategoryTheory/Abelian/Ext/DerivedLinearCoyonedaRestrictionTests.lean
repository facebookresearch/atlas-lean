/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Abelian.Ext.DerivedLinearCoyoneda
import MathlibExt.Algebra.Category.ModuleCat.RegularElementExt
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.Algebra.Module.ULift
import Mathlib.Data.ZMod.Basic

/-!
# Derived linear Ext after restriction of torsion coefficients

Restrict a lifted ZMod 3 right module to the integers. The principal quotient by three
has a nonzero degree-one class detected through its coefficient cokernel.
-/

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped ModuleCat.Algebra

noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.RestrictionComparisonTorsion

private abbrev S := ℤᵐᵒᵖ
private abbrev K := (ZMod 3)ᵐᵒᵖ
private abbrev A := ModuleCat.{1} S
private abbrev W := ModuleCat.{1} K
private abbrev D := ModuleCat.{1} S
private abbrev scalarMap : S →+* K := (Int.castRingHom (ZMod 3)).op
private abbrev restriction : W ⥤ A := ModuleCat.restrictScalars scalarMap
private abbrev X : W := ModuleCat.of K (ULift.{1} K)
private abbrev B : A := restriction.obj X
private instance : Module S B := B.isModule
private abbrev Q : A := ModuleCat.RegularElement.quotient.{0, 1} ℤ 3
private abbrev coefficientOne : B := ULift.up (MulOpposite.op (1 : ZMod 3))

private theorem threeRegular : IsLeftRegular (3 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) h

private abbrev coefficientGroup : AddCommGrpCat.{1} := AddCommGrpCat.of B
private abbrev action : coefficientGroup ⟶ coefficientGroup :=
  AddCommGrpCat.ofHom (ModuleCat.RegularElement.coefficientRightAction ℤ 3 B)

private lemma action_zero : action = 0 := by
  apply AddCommGrpCat.ext
  intro b
  apply ULift.ext
  change (MulOpposite.op (3 : ZMod 3)) * b.down = 0
  change (0 : K) * b.down = 0
  exact zero_mul _

private lemma residue_condition : action ≫ 𝟙 coefficientGroup = 0 :=
  (congrArg (fun f : coefficientGroup ⟶ coefficientGroup => f ≫ 𝟙 coefficientGroup)
    action_zero).trans zero_comp

private def residue : cokernel action ⟶ coefficientGroup :=
  cokernel.desc action (𝟙 coefficientGroup) residue_condition

private lemma residue_projection (b : B) : residue.hom ((cokernel.π action).hom b) = b :=
  ConcreteCategory.congr_hom (cokernel.π_desc action (𝟙 coefficientGroup) residue_condition) b

private abbrev extClass : Ext.{1} Q B 1 :=
  ModuleCat.RegularElement.quotientExtOneClass.{0, 1} ℤ B 3 threeRegular coefficientOne

private def extDetector : Ext.{1} Q B 1 →+ B :=
  ((ModuleCat.RegularElement.quotientExtOneIso.{0, 1} ℤ B 3 threeRegular).hom ≫ residue).hom

private lemma extDetector_class : extDetector extClass = coefficientOne := by
  have h := ModuleCat.RegularElement.quotientExtOneIso_class.{0, 1}
    ℤ B 3 threeRegular coefficientOne
  exact (congrArg residue.hom h).trans (residue_projection coefficientOne)

private abbrev F : A ⥤ D := (linearCoyoneda S A).obj (Opposite.op Q)

private abbrev V : D := (F.rightDerived 1).obj B

private def derivedComparison : F.rightDerived 1 ≅ Abelian.linearExtFunctorObj S Q 1 :=
  Abelian.rightDerivedLinearCoyonedaIsoExtFunctorObj S Q 1

private def classOne : V := (derivedComparison.inv.app B).hom extClass
private def detector : V →+ B :=
  extDetector.comp (derivedComparison.hom.app B).hom.toAddMonoidHom

private lemma detector_class : detector classOne = coefficientOne := by
  have h : (derivedComparison.hom.app B).hom classOne = extClass :=
    ModuleCat.hom_inv_apply (derivedComparison.app B) extClass
  exact (congrArg extDetector h).trans extDetector_class

private lemma class_ne_zero : classOne ≠ 0 := by
  intro h
  have hz : detector classOne = 0 := (congrArg detector h).trans detector.map_zero
  have hv : (1 : ZMod 3) = 0 :=
    congrArg (fun b : B => b.down.unop) (detector_class.symm.trans hz)
  exact one_ne_zero hv

example : scalarMap (MulOpposite.op (3 : ℤ)) = 0 := by decide

example : (MulOpposite.op (3 : ℤ) : S) ≠ 0 := by decide

example : (detector classOne).down.unop = (1 : ZMod 3) ∧ classOne ≠ 0 :=
  ⟨congrArg (fun b : B => b.down.unop) detector_class, class_ne_zero⟩

end MathlibExtTest.RestrictionComparisonTorsion
