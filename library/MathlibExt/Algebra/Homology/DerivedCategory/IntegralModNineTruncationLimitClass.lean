/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.IntegralModNineUnboundedDerivedClass
public import MathlibExt.Algebra.Homology.DerivedCategory.NegativeTruncationCoefficientNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.ExactFunctorOrdinaryDerivedDimensionZero
public import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# Torsion classes in the negative truncation cohomology limit

The exact identity coefficient functor has ordinary dimension zero. Its canonical
comparison identifies the truncation cohomology limit of the unbounded ℤ/9 complex
with its total-derived cohomology. The scalar coefficient transformation acts on
the resulting limit classes by multiplication by 3.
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
local notation "K" => integralModNineUnboundedZero
local notation "KD" => DerivedCategory.Qh.obj (Q.obj K)
local notation "SF" i => (F.totalRightDerivedNegativeTruncationHomologyTower i).obj KD

/-- The dimension-zero identity comparison and the derived chart compute the limit carrier. -/
def integralModNineTruncationLimitIso (i : ℤ) :
    limit (SF i) ≅ ModuleCat.of ℤ (ZMod 9) :=
  (F.cohomologyNegativeTruncationLimitIso 0
    F.ordinaryDerived_dimensionZero_of_preservesHomology KD i).symm ≪≫
      integralModNineUnboundedDerivedHomologyIso i

/-- A coefficient defines a class in the cohomology tower limit. -/
def integralModNineTruncationLimitClass (i : ℤ) (x : ZMod 9) : limit (SF i) :=
  (integralModNineTruncationLimitIso i).inv.hom x

/-- The limit class is the image of the corresponding total-derived class. -/
theorem integralModNineTruncationLimitClass_comparison (i : ℤ) (x : ZMod 9) :
    integralModNineTruncationLimitClass i x =
      (F.cohomologyToNegativeTruncationLimit i KD).hom
        (integralModNineUnboundedDerivedClass i x) := rfl

/-- Reading a limit class recovers its defining coefficient. -/
theorem integralModNineTruncationLimitClass_read (i : ℤ) (x : ZMod 9) :
    (integralModNineTruncationLimitIso i).hom.hom
      (integralModNineTruncationLimitClass i x) = x := by
  change ((integralModNineTruncationLimitIso i).inv ≫
    (integralModNineTruncationLimitIso i).hom).hom x = x
  rw [Iso.inv_hom_id]

/-- The class of 3 is nonzero in the cohomology tower limit. -/
theorem integralModNineTruncationLimitClass_three_ne_zero (i : ℤ) :
    integralModNineTruncationLimitClass i (3 : ZMod 9) ≠ 0 := by
  intro h
  have hx := congrArg ((integralModNineTruncationLimitIso i).hom.hom) h
  rw [integralModNineTruncationLimitClass_read, map_zero] at hx
  exact (by decide : (3 : ZMod 9) ≠ 0) hx

/-- The scalar coefficient transformation induces a map on the cohomology tower limit. -/
def integralModNineTruncationLimitCoefficientMap (i : ℤ) : limit (SF i) ⟶ limit (SF i) :=
  limMap (whiskerLeft (DerivedCategory.TStructure.t.negativeTruncationTower.obj KD)
    (whiskerRight integralModNineUnboundedDerivedCoefficientMap
      (DerivedCategory.homologyFunctor C i)))

/-- Coefficient naturality identifies the action on limit classes with scalar multiplication. -/
theorem integralModNineTruncationLimitCoefficientMap_class (i : ℤ) (x : ZMod 9) :
    (integralModNineTruncationLimitCoefficientMap i).hom
        (integralModNineTruncationLimitClass i x) =
      integralModNineTruncationLimitClass i ((3 : ℕ) • x) := by
  have h := F.cohomologyToNegativeTruncationLimit_coefficient_naturality F
    ((3 : ℕ) • 𝟙 F) i KD
  have hx := congrArg (fun f => f.hom (integralModNineUnboundedDerivedClass i x)) h
  change (F.cohomologyToNegativeTruncationLimit i KD).hom
      (((DerivedCategory.homologyFunctor C i).map
        (integralModNineUnboundedDerivedCoefficientMap.app KD)).hom
          (integralModNineUnboundedDerivedClass i x)) =
    (integralModNineTruncationLimitCoefficientMap i).hom
      ((F.cohomologyToNegativeTruncationLimit i KD).hom
        (integralModNineUnboundedDerivedClass i x)) at hx
  rw [integralModNineUnboundedDerivedCoefficientMap_class] at hx
  simpa only [integralModNineTruncationLimitClass_comparison] using hx.symm

/-- The limit coefficient map sends the class of 1 to the nonzero class of 3. -/
theorem integralModNineTruncationLimitCoefficientMap_one (i : ℤ) :
    (integralModNineTruncationLimitCoefficientMap i).hom
        (integralModNineTruncationLimitClass i (1 : ZMod 9)) =
      integralModNineTruncationLimitClass i (3 : ZMod 9) := by
  have h : (3 : ℕ) • (1 : ZMod 9) = 3 := by decide
  simpa only [h] using integralModNineTruncationLimitCoefficientMap_class i (1 : ZMod 9)

/-- The second coefficient step sends the nonzero limit class of 3 to zero. -/
theorem integralModNineTruncationLimitCoefficientMap_three (i : ℤ) :
    (integralModNineTruncationLimitCoefficientMap i).hom
      (integralModNineTruncationLimitClass i (3 : ZMod 9)) = 0 := by
  have h : (3 : ℕ) • (3 : ZMod 9) = 0 := by decide
  calc
    _ = integralModNineTruncationLimitClass i ((3 : ℕ) • (3 : ZMod 9)) :=
      integralModNineTruncationLimitCoefficientMap_class i (3 : ZMod 9)
    _ = integralModNineTruncationLimitClass i (0 : ZMod 9) :=
      congrArg (integralModNineTruncationLimitClass i) h
    _ = 0 := map_zero (integralModNineTruncationLimitIso i).inv.hom

/-- The limit coefficient action differs from the identity on the class of 1. -/
theorem integralModNineTruncationLimitCoefficientMap_ne_identity (i : ℤ) :
    integralModNineTruncationLimitCoefficientMap i ≠ 𝟙 (limit (SF i)) := by
  intro h
  have hx := congrArg
    (fun f => f.hom (integralModNineTruncationLimitClass i (1 : ZMod 9))) h
  change (integralModNineTruncationLimitCoefficientMap i).hom
      (integralModNineTruncationLimitClass i (1 : ZMod 9)) =
    integralModNineTruncationLimitClass i (1 : ZMod 9) at hx
  rw [integralModNineTruncationLimitCoefficientMap_one] at hx
  have hc := congrArg ((integralModNineTruncationLimitIso i).hom.hom) hx
  rw [integralModNineTruncationLimitClass_read, integralModNineTruncationLimitClass_read] at hc
  exact (by decide : (3 : ZMod 9) ≠ 1) hc

end CochainComplex
