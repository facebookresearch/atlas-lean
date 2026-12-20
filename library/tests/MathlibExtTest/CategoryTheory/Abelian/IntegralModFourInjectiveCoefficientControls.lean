/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveResolutionCoefficientReadout
public import MathlibExt.Algebra.Homology.DerivedCategory.SignedTargetCochainCoefficientNaturality
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Integral order-four coefficients in an actual K-injective model

The original map ℤ → ZMod4 taking one to one gives an Ext0 class of order four.
Its negative is different. Native injective resolution gives actual cocycles for
both classes. Doubling the target is nonzero, square-zero and noninvertible; its
native model descent acts nontrivially once and kills the second doubled class.
The native odd target shift retains distinct cocycle representatives.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization CategoryTheory.Abelian
open CategoryTheory.Abelian.Ext CochainComplex.HomComplex

namespace IntegralModFourInjectiveCoefficientControls

abbrev C := ModuleCat.{0} ℤ
abbrev A : C := ModuleCat.of ℤ ℤ
abbrev Y : C := ModuleCat.of ℤ (ZMod 4)

/-- The original category uses the native standard derived category. -/
instance derivedInteger : HasDerivedCategory.{1} C := HasDerivedCategory.standard C

/-- This original integral map takes the integer unit to the residue one. -/
def oneArrow : A ⟶ Y :=
  ModuleCat.ofHom ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight (1 : ZMod 4))

/-- Doubling is the sum of two actual identity coefficient maps. -/
def doubleMap : Y ⟶ Y := 𝟙 Y + 𝟙 Y

/-- The original degree-zero class is read through the native additive Ext0 equivalence. -/
def firstClass : Ext.{0} A Y 0 := Ext.addEquiv₀.symm oneArrow

/-- The doubled original coefficient class is nonzero. -/
def secondClass : Ext.{0} A Y 0 := (2 : ℕ) • firstClass

/-- The original negative class has unit coefficient three. -/
def thirdClass : Ext.{0} A Y 0 := -firstClass

private lemma four_smul_oneArrow : (4 : ℕ) • oneArrow = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (4 : ℕ) • oneArrow.hom x = 0
  rw [nsmul_eq_mul]
  norm_num

/-- The original Ext0 class is annihilated by four. -/
lemma firstClass_four_smul : (4 : ℕ) • firstClass = 0 := by
  apply Ext.addEquiv₀.injective
  simpa only [map_nsmul, firstClass, AddEquiv.apply_symm_apply, map_zero] using
    four_smul_oneArrow

/-- Doubling the original Ext0 class is still nonzero. -/
lemma secondClass_ne_zero : secondClass ≠ 0 := by
  intro h
  have hm := congrArg (fun e : Ext.{0} A Y 0 => Ext.addEquiv₀ e) h
  simp only [secondClass, map_nsmul, firstClass, AddEquiv.apply_symm_apply, map_zero] at hm
  have hv := ConcreteCategory.congr_hom hm (1 : ℤ)
  change (2 : ZMod 4) = 0 at hv
  exact (by decide : (2 : ZMod 4) ≠ 0) hv

/-- The original coefficient one and its negative three give distinct Ext0 classes. -/
lemma firstClass_ne_thirdClass : firstClass ≠ thirdClass := by
  intro h
  have hz : firstClass + firstClass = 0 :=
    (eq_neg_iff_add_eq_zero).1 (show firstClass = -firstClass from h)
  exact secondClass_ne_zero (by simpa only [secondClass, two_nsmul] using hz)

/-- Doubling is nonzero on the original residue unit. -/
lemma doubleMap_ne_zero : doubleMap ≠ 0 := by
  intro h
  have hv := ConcreteCategory.congr_hom h (1 : ZMod 4)
  change (2 : ZMod 4) = 0 at hv
  exact (by decide : (2 : ZMod 4) ≠ 0) hv

/-- The original coefficient doubling has zero square. -/
lemma doubleMap_square : doubleMap ≫ doubleMap = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x + x) + (x + x) = (0 : ZMod 4)
  calc
    _ = (4 : ZMod 4) * x := by ring
    _ = 0 := by norm_num

/-- A nonzero square-zero coefficient map cannot be invertible. -/
lemma doubleMap_not_isIso : ¬ IsIso doubleMap := by
  intro h
  letI := h
  apply doubleMap_ne_zero
  apply (cancel_epi doubleMap).1
  simpa only [comp_zero] using doubleMap_square

/-- Native enough injectives supplies the actual original target resolution. -/
def resolution : InjectiveResolution Y :=
  Classical.choice ((inferInstance : HasInjectiveResolution Y).out)

/-- This is the native K-injective integer model of ZMod4. -/
abbrev model := injectiveResolutionCochain resolution

/-- The actual target augmentation is quasi-isomorphic. -/
def augmentation := injectiveResolutionCochainAugmentation resolution

private instance smallModel :
    HasSmallLocalizedShiftedHom.{1} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ
      ((CochainComplex.singleFunctor C 0).obj A) model := by
  apply (hasSmallLocalizedShiftedHom_iff (HomologicalComplex.quasiIso C (.up ℤ)) ℤ
    DerivedCategory.Q ((CochainComplex.singleFunctor C 0).obj A) model).2
  intro a b
  infer_instance

/-- The original noninvertible doubling descends to the actual native resolution. -/
def doubleModelMap : model ⟶ model :=
  injectiveResolutionCochainMap doubleMap resolution resolution

/-- Native degree-zero homology detects that the doubled model map is not quasi-isomorphic. -/
lemma doubleModelMap_not_quasiIso : ¬ QuasiIso doubleModelMap := by
  intro h
  exact doubleMap_not_isIso
    ((injectiveResolutionCochainMap_quasiIso_iff doubleMap resolution resolution).1 h)

/-- The first target doubling is the original twice-scalar Ext class. -/
lemma firstClass_double : firstClass.comp (Ext.mk₀ doubleMap) (add_zero 0) = secondClass := by
  change (Ext.mk₀ oneArrow).comp (Ext.mk₀ (𝟙 Y + 𝟙 Y)) (add_zero 0) =
    (2 : ℕ) • Ext.mk₀ oneArrow
  simp only [Ext.mk₀_add, Ext.comp_add, Ext.comp_mk₀_id, two_nsmul]

/-- A second target doubling kills the original order-four coefficient class. -/
lemma secondClass_double : secondClass.comp (Ext.mk₀ doubleMap) (add_zero 0) = 0 := by
  rw [secondClass, two_nsmul, Ext.add_comp]
  simp only [firstClass_double]
  simpa only [secondClass, ← two_nsmul, ← mul_nsmul] using firstClass_four_smul

private lemma zero_readout :
    (CohomologyClass.mk (0 : Cocycle ((CochainComplex.singleFunctor C 0).obj A)
      model (0 : ℤ))).toShiftedHom =
        (0 : Ext.{0} A Y 0).hom ≫ (DerivedCategory.Q.map augmentation)⟦(0 : ℤ)⟧' := by
  simp [CohomologyClass.toShiftedHom_mk, ShiftedHom.map]

/-- An actual native cocycle doubles nontrivially once and has zero class
after a second doubling. -/
lemma exists_order_four_model_coefficient_cocycle :
    ∃ z : Cocycle ((CochainComplex.singleFunctor C 0).obj A) model (0 : ℤ),
      (CohomologyClass.mk z).toShiftedHom =
          firstClass.hom ≫ (DerivedCategory.Q.map augmentation)⟦(0 : ℤ)⟧' ∧
        (CohomologyClass.mk (z.postcomp doubleModelMap)).toShiftedHom =
          secondClass.hom ≫ (DerivedCategory.Q.map augmentation)⟦(0 : ℤ)⟧' ∧
        CohomologyClass.mk (z.postcomp doubleModelMap) ≠ 0 ∧
        CohomologyClass.mk ((z.postcomp doubleModelMap).postcomp doubleModelMap) = 0 := by
  obtain ⟨z, hz⟩ := exists_injectiveResolution_ext_cocycle resolution 0 firstClass
  have htwo := injectiveResolution_coefficient_cocycle_readout resolution resolution
    doubleMap 0 firstClass z hz
  rw [firstClass_double] at htwo
  have hfour := injectiveResolution_coefficient_cocycle_readout resolution resolution
    doubleMap 0 secondClass (z.postcomp doubleModelMap) htwo
  rw [secondClass_double] at hfour
  refine ⟨z, hz, htwo, ?_, ?_⟩
  · intro h
    have hzero : CohomologyClass.mk (z.postcomp doubleModelMap) =
        CohomologyClass.mk (0 : Cocycle ((CochainComplex.singleFunctor C 0).obj A)
          model (0 : ℤ)) := by simpa only [CohomologyClass.mk_zero] using h
    exact secondClass_ne_zero ((injectiveResolution_cocycle_class_eq_iff resolution 0
      secondClass 0 (z.postcomp doubleModelMap) 0 htwo zero_readout).1 hzero)
  · have hzero := (injectiveResolution_cocycle_class_eq_iff resolution 0
      (0 : Ext.{0} A Y 0) 0
      ((z.postcomp doubleModelMap).postcomp doubleModelMap) 0 hfour zero_readout).2 rfl
    simpa only [CohomologyClass.mk_zero] using hzero

/-- Actual model cocycles distinguish one from three and retain the native odd target shift. -/
lemma exists_distinct_signed_model_cocycles :
    ∃ z z' : Cocycle ((CochainComplex.singleFunctor C 0).obj A) model (0 : ℤ),
      (CohomologyClass.mk z).toShiftedHom =
          firstClass.hom ≫ (DerivedCategory.Q.map augmentation)⟦(0 : ℤ)⟧' ∧
        (CohomologyClass.mk z').toShiftedHom =
          thirdClass.hom ≫ (DerivedCategory.Q.map augmentation)⟦(0 : ℤ)⟧' ∧
        CohomologyClass.mk z ≠ CohomologyClass.mk z' ∧
        z.rightShift 1 (-1) rfl ≠ z'.rightShift 1 (-1) rfl := by
  obtain ⟨z, hz⟩ := exists_injectiveResolution_ext_cocycle resolution 0 firstClass
  obtain ⟨z', hz'⟩ := exists_injectiveResolution_ext_cocycle resolution 0 thirdClass
  have hclass : CohomologyClass.mk z ≠ CohomologyClass.mk z' := by
    intro h
    exact firstClass_ne_thirdClass
      ((injectiveResolution_cocycle_class_eq_iff resolution 0 firstClass thirdClass
        z z' hz hz').1 h)
  refine ⟨z, z', hz, hz', hclass, ?_⟩
  intro h
  apply hclass
  exact congrArg CohomologyClass.mk
    ((Cocycle.rightShiftAddEquiv 0 1 (-1) rfl).injective h)

end IntegralModFourInjectiveCoefficientControls
