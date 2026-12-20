/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.IntegralModNineUnboundedCoefficientComplex
public import MathlibExt.Algebra.Homology.DerivedCategory.ExactTotalDerivedUnit
public import MathlibExt.Algebra.Homology.DerivedCategory.CoefficientNatTransNsmul
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Derived torsion classes in every integer degree

The exact identity coefficient functor has an invertible total-derived unit.
This unit and the cochain homology charts identify the total-derived cohomology
of the unbounded zero-differential ℤ/9 complex with ℤ/9 in every degree.
The coefficient transformation given by three times the identity sends the
class of 1 to the nonzero class of 3 and then to zero.
-/

@[expose] public noncomputable section

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits

universe wC

variable [HasDerivedCategory.{wC} (ModuleCat ℤ)]

local notation "C" => ModuleCat ℤ
local notation "F" => 𝟭 C
local notation "c" => ComplexShape.up ℤ
local notation "Q" => HomotopyCategory.quotient C c
local notation "FH" => F.mapHomotopyCategory c ⋙ DerivedCategory.Qh
local notation "W" => HomotopyCategory.quasiIso C c
local notation "RF" => FH.totalRightDerived DerivedCategory.Qh W
local notation "uF" => FH.totalRightDerivedUnit DerivedCategory.Qh W
local notation "K" => integralModNineUnboundedZero
local notation "KD" => DerivedCategory.Qh.obj (Q.obj K)

/-- The exact identity unit and the cochain homology charts compute total-derived cohomology. -/
def integralModNineUnboundedDerivedHomologyIso (i : ℤ) :
    (DerivedCategory.homologyFunctor C i).obj (RF.obj KD) ≅ ModuleCat.of ℤ (ZMod 9) := by
  letI : IsIso (uF.app (Q.obj K)) := F.isIso_totalRightDerivedUnit_app_of_exact (Q.obj K)
  exact ((DerivedCategory.homologyFunctor C i).mapIso (asIso (uF.app (Q.obj K)))).symm ≪≫
    (DerivedCategory.homologyFunctorFactorsh C i).app ((F.mapHomotopyCategory c).obj (Q.obj K)) ≪≫
    (HomotopyCategory.homologyFunctor C c i).mapIso ((F.mapHomotopyCategoryFactors c).app K) ≪≫
    (HomotopyCategory.homologyFunctorFactors C c i).app ((F.mapHomologicalComplex c).obj K) ≪≫
    (HomologicalComplex.homologyFunctor C c i).mapIso
      ((Functor.mapHomologicalComplexIdIso C c).app K) ≪≫
    integralModNineUnboundedHomologyIso i

/-- A coefficient gives a class in the cohomology of the total-derived image. -/
def integralModNineUnboundedDerivedClass (i : ℤ) (x : ZMod 9) :
    (DerivedCategory.homologyFunctor C i).obj (RF.obj KD) :=
  (integralModNineUnboundedDerivedHomologyIso i).inv.hom x

/-- The derived cohomology chart reads the defining coefficient of a class. -/
theorem integralModNineUnboundedDerivedClass_read (i : ℤ) (x : ZMod 9) :
    (integralModNineUnboundedDerivedHomologyIso i).hom.hom
      (integralModNineUnboundedDerivedClass i x) = x := by
  change ((integralModNineUnboundedDerivedHomologyIso i).inv ≫
    (integralModNineUnboundedDerivedHomologyIso i).hom).hom x = x
  rw [Iso.inv_hom_id]

/-- The total-derived cohomology has a nonzero class of 3 in every degree. -/
theorem integralModNineUnboundedDerivedClass_three_ne_zero (i : ℤ) :
    integralModNineUnboundedDerivedClass i (3 : ZMod 9) ≠ 0 := by
  intro h
  have hx := congrArg ((integralModNineUnboundedDerivedHomologyIso i).hom.hom) h
  rw [integralModNineUnboundedDerivedClass_read, map_zero] at hx
  exact (by decide : (3 : ZMod 9) ≠ 0) hx

/-- The scalar coefficient transformation induces its canonical total-derived transformation. -/
def integralModNineUnboundedDerivedCoefficientMap : RF ⟶ RF :=
  Functor.rightDerivedNatTrans RF RF uF uF W
    (whiskerRight (((3 : ℕ) • 𝟙 F).mapHomotopyCategory c)
      (DerivedCategory.Qh : _ ⥤ DerivedCategory C))

/-- The canonical derived coefficient transformation retains multiplication by 3. -/
theorem integralModNineUnboundedDerivedCoefficientMap_eq :
    integralModNineUnboundedDerivedCoefficientMap = (3 : ℕ) • 𝟙 RF := by
  unfold integralModNineUnboundedDerivedCoefficientMap
  rw [NatTrans.mapHomotopyCategory_nsmul, NatTrans.mapHomotopyCategory_id]
  change Functor.rightDerivedNatTrans RF RF uF uF W
      (((Functor.whiskeringRight (HomotopyCategory C c) (HomotopyCategory C c)
        (DerivedCategory C)).obj DerivedCategory.Qh).map
          ((3 : ℕ) • 𝟙 (F.mapHomotopyCategory c))) = (3 : ℕ) • 𝟙 RF
  rw [Functor.map_nsmul, Functor.map_id, Functor.rightDerivedNatTrans_nsmul,
    Functor.rightDerivedNatTrans_id]

/-- The derived coefficient map acts on each class by multiplication of its coefficient. -/
theorem integralModNineUnboundedDerivedCoefficientMap_class (i : ℤ) (x : ZMod 9) :
    ((DerivedCategory.homologyFunctor C i).map
      (integralModNineUnboundedDerivedCoefficientMap.app KD)).hom
        (integralModNineUnboundedDerivedClass i x) =
      integralModNineUnboundedDerivedClass i ((3 : ℕ) • x) := by
  rw [integralModNineUnboundedDerivedCoefficientMap_eq]
  change ((DerivedCategory.homologyFunctor C i).map ((3 : ℕ) • 𝟙 (RF.obj KD))).hom
    (integralModNineUnboundedDerivedClass i x) =
      integralModNineUnboundedDerivedClass i ((3 : ℕ) • x)
  rw [Functor.map_nsmul, Functor.map_id]
  change (3 : ℕ) • integralModNineUnboundedDerivedClass i x =
    integralModNineUnboundedDerivedClass i ((3 : ℕ) • x)
  exact (map_nsmul (integralModNineUnboundedDerivedHomologyIso i).inv.hom 3 x).symm

/-- The derived class of 1 maps to the nonzero derived class of 3. -/
theorem integralModNineUnboundedDerivedCoefficientMap_one (i : ℤ) :
    ((DerivedCategory.homologyFunctor C i).map
      (integralModNineUnboundedDerivedCoefficientMap.app KD)).hom
        (integralModNineUnboundedDerivedClass i (1 : ZMod 9)) =
      integralModNineUnboundedDerivedClass i (3 : ZMod 9) := by
  have h : (3 : ℕ) • (1 : ZMod 9) = 3 := by decide
  simpa only [h] using integralModNineUnboundedDerivedCoefficientMap_class i (1 : ZMod 9)

/-- The next derived coefficient step sends that nonzero class of 3 to zero. -/
theorem integralModNineUnboundedDerivedCoefficientMap_three (i : ℤ) :
    ((DerivedCategory.homologyFunctor C i).map
      (integralModNineUnboundedDerivedCoefficientMap.app KD)).hom
        (integralModNineUnboundedDerivedClass i (3 : ZMod 9)) = 0 := by
  have h : (3 : ℕ) • (3 : ZMod 9) = 0 := by decide
  calc
    _ = integralModNineUnboundedDerivedClass i ((3 : ℕ) • (3 : ZMod 9)) :=
      integralModNineUnboundedDerivedCoefficientMap_class i (3 : ZMod 9)
    _ = integralModNineUnboundedDerivedClass i (0 : ZMod 9) :=
      congrArg (integralModNineUnboundedDerivedClass i) h
    _ = 0 := map_zero (integralModNineUnboundedDerivedHomologyIso i).inv.hom

/-- The derived coefficient action on the class of 1 differs from the identity. -/
theorem integralModNineUnboundedDerivedCoefficientMap_ne_identity (i : ℤ) :
    (DerivedCategory.homologyFunctor C i).map
        (integralModNineUnboundedDerivedCoefficientMap.app KD) ≠
      𝟙 ((DerivedCategory.homologyFunctor C i).obj (RF.obj KD)) := by
  intro h
  have hx := congrArg
    (fun f => f.hom (integralModNineUnboundedDerivedClass i (1 : ZMod 9))) h
  change ((DerivedCategory.homologyFunctor C i).map
      (integralModNineUnboundedDerivedCoefficientMap.app KD)).hom
        (integralModNineUnboundedDerivedClass i (1 : ZMod 9)) =
    integralModNineUnboundedDerivedClass i (1 : ZMod 9) at hx
  rw [integralModNineUnboundedDerivedCoefficientMap_one] at hx
  have hc := congrArg ((integralModNineUnboundedDerivedHomologyIso i).hom.hom) hx
  rw [integralModNineUnboundedDerivedClass_read, integralModNineUnboundedDerivedClass_read] at hc
  exact (by decide : (3 : ZMod 9) ≠ 1) hc

end CochainComplex
