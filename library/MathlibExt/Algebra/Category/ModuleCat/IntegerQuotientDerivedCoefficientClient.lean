/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerivedCoefficientResolutionCalculus
public import MathlibExt.CategoryTheory.Abelian.RightDerivedZeroCoefficientFaithfulness
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.TorsionFree

import Mathlib.Tactic.NormNum

/-!
# A nonflat integer restriction client for ordinary derived coefficients

Restriction along the quotient map from the integers to `ZMod 4` is the native
exact restriction-of-scalars functor. The quotient module is not flat over the
integers. Doubling on the restricted modules is a nonzero, nonidentity
coefficient transformation whose square is zero.

The canonical ordinary unit and chosen-resolution charts compute that
transformation. Canonical degree-zero normalization detects its nonzero and
nonidentity behavior. These constructions use injective resolutions of modules
over `ZMod 4`, without assuming that restriction preserves injectives.
-/

@[expose] public noncomputable section

namespace CategoryTheory.IntegerQuotientDerivedCoefficientClient

open Limits

/-- The actual restriction functor along the integer quotient map. -/
abbrev integerQuotientRestriction : ModuleCat.{0} (ZMod 4) ⥤ ModuleCat.{0} ℤ :=
  ModuleCat.restrictScalars (Int.castRingHom (ZMod 4))

/-- Doubling is a coefficient transformation of the actual restriction functor. -/
def integerQuotientDouble : integerQuotientRestriction ⟶ integerQuotientRestriction :=
  𝟙 integerQuotientRestriction + 𝟙 integerQuotientRestriction

@[simp]
theorem integerQuotientDouble_app_apply (M : ModuleCat.{0} (ZMod 4)) (x : M) :
    (integerQuotientDouble.app M).hom x = x + x := rfl

/-- A concrete nonzero element is killed by the nonzero integer four. -/
theorem integerQuotient_has_integer_torsion :
    ∃ x : ZMod 4, x ≠ 0 ∧ (4 : ℤ) • x = 0 := by
  refine ⟨1, ?_, ?_⟩
  · norm_num
  · norm_num [zsmul_eq_mul]

/-- The quotient ring used by the client is genuinely nonflat over the integers. -/
theorem integerQuotient_not_flat : ¬ Module.Flat ℤ (ZMod 4) := by
  intro hflat
  letI : Module.Flat ℤ (ZMod 4) := hflat
  have hfour : (4 : ℤ) ≠ 0 := by norm_num
  have hregular : IsRegular (4 : ℤ) := by
    constructor
    · intro x y hxy
      exact mul_left_cancel₀ hfour hxy
    · intro x y hxy
      exact mul_right_cancel₀ hfour hxy
  have hinjective : IsSMulRegular (ZMod 4) (4 : ℤ) :=
    Module.Flat.isSMulRegular_of_isRegular hregular
  have hsmul : (4 : ℤ) • (1 : ZMod 4) = (4 : ℤ) • (0 : ZMod 4) := by
    norm_num [zsmul_eq_mul]
  have hone : (1 : ZMod 4) = 0 := hinjective hsmul
  norm_num at hone

/-- Doubling has an actual square-zero coefficient composition. -/
theorem integerQuotientDouble_comp_self : integerQuotientDouble ≫ integerQuotientDouble = 0 := by
  ext M x
  change (x + x) + (x + x) = 0
  have hfour : ((1 : ZMod 4) + 1) + (1 + 1) = 0 := by norm_num
  calc
    (x + x) + (x + x) = (((1 : ZMod 4) + 1) + (1 + 1)) • x := by
      simp only [add_smul, one_smul]
    _ = 0 := by rw [hfour, zero_smul]

/-- The coefficient map is nonzero on the free rank-one quotient module. -/
theorem integerQuotientDouble_ne_zero : integerQuotientDouble ≠ 0 := by
  intro h
  have hone := congrArg
    (fun η : integerQuotientRestriction ⟶ integerQuotientRestriction =>
      (η.app (ModuleCat.of (ZMod 4) (ZMod 4))).hom (1 : ZMod 4)) h
  change (1 : ZMod 4) + 1 = 0 at hone
  norm_num at hone

/-- The same concrete module distinguishes doubling from identity. -/
theorem integerQuotientDouble_ne_id : integerQuotientDouble ≠ 𝟙 integerQuotientRestriction := by
  intro h
  have hone := congrArg
    (fun η : integerQuotientRestriction ⟶ integerQuotientRestriction =>
      (η.app (ModuleCat.of (ZMod 4) (ZMod 4))).hom (1 : ZMod 4)) h
  change (1 : ZMod 4) + 1 = 1 at hone
  norm_num at hone

/-- The actual canonical ordinary unit commutes with the nonidentity coefficient. -/
@[reassoc]
theorem integerQuotientDouble_ordinary_unit (M : ModuleCat.{0} (ZMod 4)) :
    integerQuotientDouble.app M ≫ integerQuotientRestriction.toRightDerivedZero.app M =
      integerQuotientRestriction.toRightDerivedZero.app M ≫
        (integerQuotientDouble.rightDerived 0).app M :=
  NatTrans.toRightDerivedZero_coefficient_naturality_app integerQuotientDouble M

/-- A chosen source resolution computes this actual coefficient map in every degree. -/
@[reassoc]
theorem integerQuotientDouble_ordinary_model
    (M : ModuleCat.{0} (ZMod 4)) (I : InjectiveResolution M) (n : ℕ) :
    (integerQuotientDouble.rightDerived n).app M ≫
        (I.isoRightDerivedObj integerQuotientRestriction n).hom =
      (I.isoRightDerivedObj integerQuotientRestriction n).hom ≫
        (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).map
          ((integerQuotientDouble.mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex) :=
  I.rightDerived_coefficient_comp_model_hom integerQuotientDouble n

/-- The nonidentity unit square and the native computing chart form one diagram. -/
@[reassoc]
theorem integerQuotientDouble_ordinary_unit_model
    (M : ModuleCat.{0} (ZMod 4)) (I : InjectiveResolution M) :
    integerQuotientDouble.app M ≫ integerQuotientRestriction.toRightDerivedZero.app M ≫
        (I.isoRightDerivedObj integerQuotientRestriction 0).hom =
      integerQuotientRestriction.toRightDerivedZero.app M ≫
        (I.isoRightDerivedObj integerQuotientRestriction 0).hom ≫
          (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 0).map
            ((integerQuotientDouble.mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex) := by
  have hu := integerQuotientDouble_ordinary_unit M
  have hm := integerQuotientDouble_ordinary_model M I 0
  calc
    _ = (integerQuotientDouble.app M ≫ integerQuotientRestriction.toRightDerivedZero.app M) ≫
        (I.isoRightDerivedObj integerQuotientRestriction 0).hom := (Category.assoc _ _ _).symm
    _ = (integerQuotientRestriction.toRightDerivedZero.app M ≫
        (integerQuotientDouble.rightDerived 0).app M) ≫
          (I.isoRightDerivedObj integerQuotientRestriction 0).hom := by rw [hu]
    _ = integerQuotientRestriction.toRightDerivedZero.app M ≫
        ((integerQuotientDouble.rightDerived 0).app M ≫
          (I.isoRightDerivedObj integerQuotientRestriction 0).hom) := Category.assoc _ _ _
    _ = _ := by rw [hm]

/-- The actual coefficient cochain map already has square zero before homology. -/
theorem integerQuotientDouble_model_comp_self
    (M : ModuleCat.{0} (ZMod 4)) (I : InjectiveResolution M) :
    InjectiveResolution.coefficientCochainMap I I (𝟙 I.cocomplex) integerQuotientDouble ≫
        InjectiveResolution.coefficientCochainMap I I (𝟙 I.cocomplex) integerQuotientDouble = 0 := by
  have h := InjectiveResolution.coefficientCochainMap_comp I I I
    (𝟙 I.cocomplex) (𝟙 I.cocomplex) integerQuotientDouble integerQuotientDouble
  rw [Category.id_comp, integerQuotientDouble_comp_self,
    InjectiveResolution.coefficientCochainMap_zero] at h
  exact h.symm

private theorem integerQuotientRestriction_rightDerived_zero (n : ℕ) :
    (0 : integerQuotientRestriction ⟶ integerQuotientRestriction).rightDerived n = 0 := by
  ext M
  let I := injectiveResolution M
  have h := I.rightDerived_coefficient_comp_model_hom
    (0 : integerQuotientRestriction ⟶ integerQuotientRestriction) n
  have hc : ((0 : integerQuotientRestriction ⟶ integerQuotientRestriction).mapHomologicalComplex
      (ComplexShape.up ℕ)).app I.cocomplex = 0 := by
    ext i
    rfl
  rw [hc, Functor.map_zero, CategoryTheory.Limits.comp_zero] at h
  apply (cancel_mono (I.isoRightDerivedObj integerQuotientRestriction n).hom).mp
  simpa only [CategoryTheory.Limits.zero_comp] using h

/-- Native ordinary right derivation retains the actual square-zero coefficient relation. -/
theorem integerQuotientDouble_rightDerived_comp_self (n : ℕ) :
    integerQuotientDouble.rightDerived n ≫ integerQuotientDouble.rightDerived n = 0 := by
  rw [← NatTrans.rightDerived_comp, integerQuotientDouble_comp_self]
  exact integerQuotientRestriction_rightDerived_zero n

/-- Canonical degree-zero normalization detects this nonzero coefficient map. -/
theorem integerQuotientDouble_rightDerived_zero_ne_zero :
    integerQuotientDouble.rightDerived 0 ≠ 0 := by
  intro h
  exact integerQuotientDouble_ne_zero
    ((NatTrans.ordinaryZeroCoefficient_eq_zero_iff integerQuotientDouble).mp h)

/-- The canonical ordinary degree-zero coefficient map is genuinely nonidentity. -/
theorem integerQuotientDouble_rightDerived_zero_ne_id :
    integerQuotientDouble.rightDerived 0 ≠ 𝟙 (integerQuotientRestriction.rightDerived 0) := by
  intro h
  exact integerQuotientDouble_ne_id
    ((NatTrans.ordinaryZeroCoefficient_eq_id_iff integerQuotientDouble).mp h)

/-- The nonzero square-zero degree-zero coefficient map cannot be an isomorphism. -/
theorem integerQuotientDouble_rightDerived_zero_not_isIso :
    ¬ IsIso (integerQuotientDouble.rightDerived 0) := by
  intro h
  letI : IsIso (integerQuotientDouble.rightDerived 0) := h
  have hsquare := integerQuotientDouble_rightDerived_comp_self 0
  have hcancel : integerQuotientDouble.rightDerived 0 ≫ integerQuotientDouble.rightDerived 0 =
      integerQuotientDouble.rightDerived 0 ≫ 0 := by
    simpa only [CategoryTheory.Limits.comp_zero] using hsquare
  exact integerQuotientDouble_rightDerived_zero_ne_zero
    ((cancel_epi (integerQuotientDouble.rightDerived 0)).mp hcancel)

end CategoryTheory.IntegerQuotientDerivedCoefficientClient
