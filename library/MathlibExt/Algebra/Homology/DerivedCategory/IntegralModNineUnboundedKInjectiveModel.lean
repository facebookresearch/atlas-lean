/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.UnboundedKInjectiveModelUnit
public import MathlibExt.Algebra.Homology.DerivedCategory.IntegralModNineUnboundedDerivedClass

/-!
# Coefficient classes in an unbounded K-injective model

The zero-differential complex with `ℤ/9ℤ` in every integer degree is mapped to
its functorial K-injective model. The computed model comparison transports its
derived coefficient classes, and multiplication by three sends one to a
nonzero three and then to zero in every degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex

universe wC

variable [HasDerivedCategory.{wC} (ModuleCat ℤ)]

local notation "C" => ModuleCat ℤ
local notation "F" => 𝟭 C
local notation "K" => integralModNineUnboundedZero
local notation "FH" => F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh
local notation "W" => HomotopyCategory.quasiIso C (.up ℤ)
local notation "RF" => FH.totalRightDerived DerivedCategory.Qh W

/-- The functorial K-injective model of the unbounded zero-differential complex. -/
abbrev integralModNineUnboundedKInjectiveModel : CochainComplex C ℤ :=
  (CochainComplex.kInjectiveResolutionFunctor C).obj K

/-- The functorial quasi-isomorphism to the K-injective model. -/
def integralModNineUnboundedKInjectiveMap : K ⟶ integralModNineUnboundedKInjectiveModel :=
  (CochainComplex.kInjectiveResolutionInclusion C).app K

local notation "I" => integralModNineUnboundedKInjectiveModel
local notation "q" => integralModNineUnboundedKInjectiveMap
local notation "E" => F.totalRightDerivedObjIsoOfKInjectiveModel K I q (by infer_instance)
local notation "χ" => RF.mapIso ((DerivedCategory.quotientCompQhIso C).app K) ≪≫ E

/-- The model comparison reads the total cochain unit as the mapped model map. -/
lemma integralModNineUnboundedKInjective_unit :
    F.totalRightDerivedCochainUnit.app K ≫ E.hom =
      DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map q) :=
  F.totalRightDerivedObjIsoOfKInjectiveModel_cochainUnit K I q (by infer_instance)

/-- The coefficient readout on the derived cohomology of the K-injective model. -/
def integralModNineUnboundedKInjectiveHomologyIso (n : ℤ) :
    (DerivedCategory.homologyFunctor C n).obj
        (DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj I)) ≅
      ModuleCat.of ℤ (ZMod 9) :=
  ((DerivedCategory.homologyFunctor C n).mapIso χ).symm ≪≫
    integralModNineUnboundedDerivedHomologyIso n

/-- A derived coefficient class transported through the computed model comparison. -/
def integralModNineUnboundedKInjectiveClass (n : ℤ) (x : ZMod 9) :
    (DerivedCategory.homologyFunctor C n).obj
      (DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj I)) :=
  ((DerivedCategory.homologyFunctor C n).map χ.hom).hom
    (integralModNineUnboundedDerivedClass n x)

/-- The zero coefficient gives the zero class in the model. -/
@[simp]
lemma integralModNineUnboundedKInjectiveClass_zero (n : ℤ) :
    integralModNineUnboundedKInjectiveClass n (0 : ZMod 9) = 0 := by
  simp [integralModNineUnboundedKInjectiveClass, integralModNineUnboundedDerivedClass]

/-- The model readout recovers the defining coefficient. -/
lemma integralModNineUnboundedKInjectiveClass_read (n : ℤ) (x : ZMod 9) :
    (integralModNineUnboundedKInjectiveHomologyIso n).hom.hom
      (integralModNineUnboundedKInjectiveClass n x) = x := by
  simp [integralModNineUnboundedKInjectiveClass,
    integralModNineUnboundedKInjectiveHomologyIso,
    integralModNineUnboundedDerivedClass_read]

/-- The transported coefficient three remains nonzero. -/
lemma integralModNineUnboundedKInjectiveClass_three_ne_zero (n : ℤ) :
    integralModNineUnboundedKInjectiveClass n (3 : ZMod 9) ≠ 0 := by
  intro h
  have hh := congrArg (fun z =>
    (integralModNineUnboundedKInjectiveHomologyIso n).hom.hom z) h
  rw [integralModNineUnboundedKInjectiveClass_read, map_zero] at hh
  norm_num at hh

/-- Scalar multiplication acts on the transported coefficient classes. -/
lemma integralModNineUnboundedKInjectiveClass_nsmul (n : ℤ) (x : ZMod 9) (r : ℕ) :
    r • integralModNineUnboundedKInjectiveClass n x =
      integralModNineUnboundedKInjectiveClass n (r • x) := by
  simp [integralModNineUnboundedKInjectiveClass, integralModNineUnboundedDerivedClass,
    map_nsmul]

/-- Multiplication by three on the model complex has the expected coefficient action. -/
lemma integralModNineUnboundedKInjective_coefficient_three (n : ℤ) (x : ZMod 9) :
    ((DerivedCategory.homologyFunctor C n).map
        (DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map ((3 : ℕ) • 𝟙 I)))).hom
          (integralModNineUnboundedKInjectiveClass n x) =
      integralModNineUnboundedKInjectiveClass n ((3 : ℕ) • x) := by
  simpa [Functor.map_nsmul, Functor.map_id] using
    integralModNineUnboundedKInjectiveClass_nsmul n x 3

/-- Multiplication by three sends the coefficient one to a nonzero coefficient three. -/
lemma integralModNineUnboundedKInjective_coefficient_one (n : ℤ) :
    ((DerivedCategory.homologyFunctor C n).map
        (DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map ((3 : ℕ) • 𝟙 I)))).hom
          (integralModNineUnboundedKInjectiveClass n (1 : ZMod 9)) =
      integralModNineUnboundedKInjectiveClass n (3 : ZMod 9) := by
  simpa using integralModNineUnboundedKInjective_coefficient_three n (1 : ZMod 9)

/-- A second multiplication by three kills the nonzero coefficient three. -/
lemma integralModNineUnboundedKInjective_coefficient_three_zero (n : ℤ) :
    ((DerivedCategory.homologyFunctor C n).map
        (DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map ((3 : ℕ) • 𝟙 I)))).hom
          (integralModNineUnboundedKInjectiveClass n (3 : ZMod 9)) = 0 := by
  have h := integralModNineUnboundedKInjective_coefficient_three n (3 : ZMod 9)
  norm_num at h
  exact h

end CochainComplex
