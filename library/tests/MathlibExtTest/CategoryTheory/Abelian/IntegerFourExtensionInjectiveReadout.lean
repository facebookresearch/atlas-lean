/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveResolutionCoefficientReadout
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.NatInt
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.NormNum

/-!
# An original order-four integer extension in a native K-injective model

The actual sequence ℤ --4--> ℤ --mod4--> ZMod4 is short exact. Native
contravariant Ext exactness proves that doubling its extension class is nonzero,
while postcomposition by four kills it. The original class and its negative are
therefore different. Native injective resolution turns these into actual
cocycles, and the noninvertible integer coefficient two acts nontrivially.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization CategoryTheory.Abelian
open CategoryTheory.Abelian.Ext CochainComplex.HomComplex

namespace IntegerFourExtensionInjectiveReadout

abbrev C := ModuleCat.{0} ℤ
abbrev Y : C := ModuleCat.of ℤ ℤ
abbrev X : C := ModuleCat.of ℤ (ZMod 4)

/-- The original integer-module category uses its native standard derived category. -/
instance derivedInteger : HasDerivedCategory.{1} C := HasDerivedCategory.standard C

/-- The original first arrow is multiplication by four on the integer module. -/
def inclusion : Y ⟶ Y := (4 : ℕ) • 𝟙 Y

/-- The original coefficient two is the sum of two integer identity maps. -/
def twoMap : Y ⟶ Y := 𝟙 Y + 𝟙 Y

/-- The actual reduction homomorphism is integer cast into ZMod4. -/
def reductionAdd : ℤ →+ ZMod 4 := (Int.castRingHom (ZMod 4)).toAddMonoidHom

/-- The same reduction is an original integer-module morphism. -/
def reduction : Y ⟶ X := ModuleCat.ofHom
  { toFun := reductionAdd
    map_add' := reductionAdd.map_add
    map_smul' := fun n x => by
      simpa only [Int.cast_smul_eq_zsmul] using map_zsmul reductionAdd n x }

@[simp]
lemma inclusion_apply (x : ℤ) : inclusion x = 4 * x := by
  simp [inclusion, nsmul_eq_mul]

@[simp]
lemma reduction_apply (x : ℤ) : reduction x = (x : ZMod 4) := rfl

/-- The original multiplication and reduction arrows form the actual integer sequence. -/
def sequence : ShortComplex C := ShortComplex.mk inclusion reduction (by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change reduction (inclusion x) = 0
  rw [inclusion_apply, reduction_apply, Int.cast_mul]
  norm_num)

/-- Multiplication by four is injective and reduction is surjective, with the original kernel. -/
lemma sequence_shortExact : sequence.ShortExact := by
  have hexact : sequence.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    change (x : ZMod 4) = 0 at hx
    obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 4).1 hx
    refine ⟨n, ?_⟩
    change inclusion n = x
    exact (inclusion_apply n).trans hn.symm
  have hmono : Mono inclusion := (ModuleCat.mono_iff_injective inclusion).2 (by
    intro x y h
    rw [inclusion_apply, inclusion_apply] at h
    omega)
  have hepi : Epi reduction := (ModuleCat.epi_iff_surjective reduction).2 (by
    intro x
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective x
    exact ⟨n, hn⟩)
  exact ShortComplex.ShortExact.mk' hexact hmono hepi

/-- The native class is the original nonsplit integer extension. -/
def originalClass : Ext.{0} X Y 1 := sequence_shortExact.extClass

/-- No integer endomorphism can extend the coefficient two across multiplication by four. -/
lemma coefficient_two_no_lift : ¬ ∃ g : Y ⟶ Y, inclusion ≫ g = twoMap := by
  rintro ⟨g, hg⟩
  have he : g.hom (4 : ℤ) = 2 := by
    simpa [inclusion_apply, twoMap] using ConcreteCategory.congr_hom hg (1 : ℤ)
  have hs := g.hom.map_smul (4 : ℤ) (1 : ℤ)
  change g.hom (4 : ℤ) = 4 * g.hom (1 : ℤ) at hs
  omega

/-- Native Ext exactness proves the doubled original extension class is nonzero. -/
lemma originalClass_coefficient_two_ne_zero :
    originalClass.comp (Ext.mk₀ twoMap) (add_zero 1) ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ := Ext.contravariant_sequence_exact₁ sequence_shortExact Y
    (Ext.mk₀ twoMap) (by rfl) h
  rw [← Ext.mk₀_homEquiv₀_apply a, Ext.mk₀_comp_mk₀] at ha
  change Ext.addEquiv₀.symm (inclusion ≫ Ext.homEquiv₀ a) = Ext.addEquiv₀.symm twoMap at ha
  exact coefficient_two_no_lift ⟨Ext.homEquiv₀ a, Ext.addEquiv₀.symm.injective ha⟩

/-- The original nonzero extension is annihilated by postcomposition with four. -/
lemma originalClass_coefficient_four_zero :
    originalClass.comp (Ext.mk₀ inclusion) (add_zero 1) = 0 :=
  sequence_shortExact.extClass_comp

/-- The original integer extension is nonzero before any model comparison. -/
lemma originalClass_ne_zero : originalClass ≠ 0 := by
  intro h
  apply originalClass_coefficient_two_ne_zero
  simp only [h, Ext.zero_comp]

/-- The original ZMod4 source is nonprojective. -/
lemma original_source_not_projective : ¬ Projective X := by
  intro h
  letI := h
  exact originalClass_ne_zero (Ext.eq_zero_of_projective originalClass)

private lemma coefficient_two_is_sum :
    originalClass.comp (Ext.mk₀ twoMap) (add_zero 1) = originalClass + originalClass := by
  simp only [twoMap, Ext.mk₀_add, Ext.comp_add, Ext.comp_mk₀_id]

/-- The original order-four extension is different from its negative. -/
lemma originalClass_ne_neg : originalClass ≠ -originalClass := by
  intro h
  apply originalClass_coefficient_two_ne_zero
  exact coefficient_two_is_sum.trans ((eq_neg_iff_add_eq_zero).1 h)

/-- Native enough injectives supplies the actual target resolution of the integer module. -/
def resolution : InjectiveResolution Y :=
  Classical.choice ((inferInstance : HasInjectiveResolution Y).out)

/-- The target is the original K-injective integer cochain model. -/
abbrev model := injectiveResolutionCochain resolution

/-- The original resolution carries its native quasi-isomorphic augmentation. -/
def augmentation := injectiveResolutionCochainAugmentation resolution

private instance smallModel :
    HasSmallLocalizedShiftedHom.{1} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ
      ((CochainComplex.singleFunctor C 0).obj X) model := by
  apply (hasSmallLocalizedShiftedHom_iff (HomologicalComplex.quasiIso C (.up ℤ)) ℤ
    DerivedCategory.Q ((CochainComplex.singleFunctor C 0).obj X) model).2
  intro a b
  infer_instance

/-- The original noninvertible coefficient two descends to this actual model. -/
def twoModelMap : model ⟶ model :=
  injectiveResolutionCochainMap twoMap resolution resolution

/-- The actual integer coefficient two is noninvertible. -/
lemma twoMap_not_isIso : ¬ IsIso twoMap := by
  intro h
  letI := h
  obtain ⟨x, hx⟩ := ((ModuleCat.epi_iff_surjective twoMap).1 inferInstance) (1 : ℤ)
  change x + x = 1 at hx
  omega

/-- Native degree-zero homology detects the noninvertibility of the descended coefficient. -/
lemma twoModelMap_not_quasiIso : ¬ QuasiIso twoModelMap := by
  intro h
  exact twoMap_not_isIso
    ((injectiveResolutionCochainMap_quasiIso_iff twoMap resolution resolution).1 h)

/-- The original coefficient four descends to that same model. -/
def fourModelMap : model ⟶ model :=
  injectiveResolutionCochainMap inclusion resolution resolution

private lemma zero_readout :
    (CohomologyClass.mk (0 : Cocycle ((CochainComplex.singleFunctor C 0).obj X)
      model (1 : ℤ))).toShiftedHom =
        (0 : Ext.{0} X Y 1).hom ≫ (DerivedCategory.Q.map augmentation)⟦(1 : ℤ)⟧' := by
  simp [CohomologyClass.toShiftedHom_mk, ShiftedHom.map]

/-- An actual native cocycle retains the nonzero doubled class and is killed by coefficient four. -/
lemma exists_order_four_extension_cocycle :
    ∃ z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) model (1 : ℤ),
      (CohomologyClass.mk z).toShiftedHom =
          originalClass.hom ≫ (DerivedCategory.Q.map augmentation)⟦(1 : ℤ)⟧' ∧
        CohomologyClass.mk (z.postcomp twoModelMap) ≠ 0 ∧
        CohomologyClass.mk (z.postcomp fourModelMap) = 0 := by
  obtain ⟨z, hz⟩ := exists_injectiveResolution_ext_cocycle resolution 1 originalClass
  have htwo := injectiveResolution_coefficient_cocycle_readout resolution resolution
    twoMap 1 originalClass z hz
  have hfour := injectiveResolution_coefficient_cocycle_readout resolution resolution
    inclusion 1 originalClass z hz
  rw [originalClass_coefficient_four_zero] at hfour
  refine ⟨z, hz, ?_, ?_⟩
  · intro h
    have hc : CohomologyClass.mk (z.postcomp twoModelMap) =
        CohomologyClass.mk (0 : Cocycle ((CochainComplex.singleFunctor C 0).obj X)
          model (1 : ℤ)) := by simpa only [CohomologyClass.mk_zero] using h
    exact originalClass_coefficient_two_ne_zero
      ((injectiveResolution_cocycle_class_eq_iff resolution 1
        (originalClass.comp (Ext.mk₀ twoMap) (add_zero 1)) 0
        (z.postcomp twoModelMap) 0 htwo zero_readout).1 hc)
  · have hc := (injectiveResolution_cocycle_class_eq_iff resolution 1 (0 : Ext.{0} X Y 1) 0
      (z.postcomp fourModelMap) 0 hfour zero_readout).2 rfl
    simpa only [CohomologyClass.mk_zero] using hc

end IntegerFourExtensionInjectiveReadout
