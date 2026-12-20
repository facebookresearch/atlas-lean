/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.UnitSourceExtInjectiveModelRange
public import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveResolutionCochainModel
public import MathlibExt.Algebra.Homology.DerivedCategory.InjectiveCocycleCoefficientReadout
public import MathlibExtTest.CategoryTheory.Abelian.F2NonexactUnitTransferDefect
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# A genuine K-injective cocycle outside the source-unit transfer image

Native injective resolutions of the original F₂ module and its restricted
integer module give actual integer cochain models. The nonsplit ZMod2 → ZMod4
→ ZMod2 class has a nonzero native cocycle in the target model. That class is
outside the unit-model image because every original degree-one F₂ Ext class
is zero. The source functor remains nonexact and nonfull.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization CategoryTheory.Abelian
open CategoryTheory.Abelian.Ext CochainComplex.HomComplex

namespace F2InjectiveCocycleTransferObstruction

open F2UnitTransferDefect

private instance primeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩
private instance returnAdditive : G.Additive := by dsimp [G]; infer_instance
private instance returnLimits : PreservesFiniteLimits G := by dsimp [G]; infer_instance
private instance returnColimits : PreservesFiniteColimits G := by dsimp [G]; infer_instance

/-- The original integer-module category uses its native standard derived category. -/
instance derivedInteger : HasDerivedCategory.{1} C := HasDerivedCategory.standard C

/-- The original F₂-module category uses its native standard derived category. -/
instance derivedField : HasDerivedCategory.{1} D := HasDerivedCategory.standard D

private instance smallInteger (K L : CochainComplex C ℤ) :
    HasSmallLocalizedShiftedHom.{1} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ K L := by
  apply (hasSmallLocalizedShiftedHom_iff
    (HomologicalComplex.quasiIso C (.up ℤ)) ℤ DerivedCategory.Q K L).2
  intro a b
  infer_instance

private instance smallField (K L : CochainComplex D ℤ) :
    HasSmallLocalizedShiftedHom.{1} (HomologicalComplex.quasiIso D (.up ℤ)) ℤ K L := by
  apply (hasSmallLocalizedShiftedHom_iff
    (HomologicalComplex.quasiIso D (.up ℤ)) ℤ DerivedCategory.Q K L).2
  intro a b
  infer_instance

/-- Native enough injectives supplies an original resolution of the regular F₂ module. -/
def sourceResolution : InjectiveResolution M :=
  Classical.choice ((inferInstance : HasInjectiveResolution M).out)

/-- Native enough injectives supplies an original resolution of its restricted integer module. -/
def targetResolution : InjectiveResolution X :=
  Classical.choice ((inferInstance : HasInjectiveResolution X).out)

/-- The original source resolution extends to an actual K-injective integer cochain model. -/
abbrev sourceModel := injectiveResolutionCochain sourceResolution

/-- The original target resolution extends to an actual K-injective integer cochain model. -/
abbrev targetModel := injectiveResolutionCochain targetResolution

/-- The source model carries the native quasi-isomorphic augmentation of the F₂ module. -/
def sourceAugmentation := injectiveResolutionCochainAugmentation sourceResolution

/-- The target model carries the native quasi-isomorphic augmentation of the integer module. -/
def targetAugmentation := injectiveResolutionCochainAugmentation targetResolution

/-- The original nonsplit integer extension is read in the actual K-injective target model. -/
def obstructionClass :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) targetModel (1 : ℤ) :=
  (CohomologyClass.equivOfIsKInjective
    (K := (CochainComplex.singleFunctor C 0).obj X) (L := targetModel) (n := (1 : ℤ))).symm
      ((SmallShiftedHom.equiv (HomologicalComplex.quasiIso C (.up ℤ))
        DerivedCategory.Q).symm
          (originalClass.hom ≫ (DerivedCategory.Q.map targetAugmentation)⟦(1 : ℤ)⟧'))

/-- The obstruction model retains the original degree-one Ext morphism. -/
lemma obstructionClass_readout : obstructionClass.toShiftedHom =
    originalClass.hom ≫ (DerivedCategory.Q.map targetAugmentation)⟦(1 : ℤ)⟧' := by
  rw [← CohomologyClass.equiv_toSmallShiftedHom_eq_toShiftedHom]
  change SmallShiftedHom.equiv (HomologicalComplex.quasiIso C (.up ℤ)) DerivedCategory.Q
    (CohomologyClass.equivOfIsKInjective obstructionClass) = _
  simp only [obstructionClass, Equiv.apply_symm_apply]

/-- The original nonsplit class cannot lie in the actual unit-model class image. -/
lemma obstructionClass_not_in_image :
    obstructionClass ∉
      (injectiveUnitModelClassMap F G η sourceAugmentation targetAugmentation
        (𝟙 X) (1 : ℤ)).range := by
  rw [injectiveUnitModelClassMap_range_iff_transfer_range F G η sourceAugmentation
    targetAugmentation (𝟙 X) 1 originalClass obstructionClass obstructionClass_readout]
  rintro ⟨a, ha⟩
  have hzero := degree_one_source_zero a
  have ht : unitSourceExtTransfer F G η (𝟙 X) 1 a = 0 := by
    rw [hzero]
    exact (unitSourceExtTransfer F G η (𝟙 X) 1).map_zero
  exact originalClass_ne_zero (ha.symm.trans ht)

/-- A model class outside the additive transfer image is nonzero. -/
lemma obstructionClass_ne_zero : obstructionClass ≠ 0 := by
  intro h
  apply obstructionClass_not_in_image
  rw [h]
  exact ⟨0, (injectiveUnitModelClassMap F G η sourceAugmentation targetAugmentation
    (𝟙 X) (1 : ℤ)).map_zero⟩

/-- The native quotient has an actual nonzero cocycle representative outside the model image. -/
lemma exists_nonzero_obstruction_cocycle :
    ∃ z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) targetModel (1 : ℤ),
      CohomologyClass.mk z = obstructionClass ∧ CohomologyClass.mk z ≠ 0 ∧
        CohomologyClass.mk z ∉
          (injectiveUnitModelClassMap F G η sourceAugmentation targetAugmentation
            (𝟙 X) (1 : ℤ)).range := by
  obtain ⟨z, hz⟩ := obstructionClass.mk_surjective
  exact ⟨z, hz, by simpa only [hz] using obstructionClass_ne_zero,
    by simpa only [hz] using obstructionClass_not_in_image⟩

end F2InjectiveCocycleTransferObstruction
