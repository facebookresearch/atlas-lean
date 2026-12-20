/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveResolutionCoefficientReadout
public import MathlibExtTest.CategoryTheory.Abelian.F2InjectiveCocycleTransferObstruction
public import MathlibExtTest.CategoryTheory.Abelian.F2TransferDefectNoncommutingMatrices

/-!
# Noninvertible matrices on an actual K-injective degree-one cocycle

The original two off-diagonal F₂ matrices descend to a native injective resolution
of the restricted coefficient module. Both descended maps fail to be
quasi-isomorphisms. An actual native cocycle reads the original nonzero second
extension class; one ordered coefficient action fixes its class and the reverse
order kills it. No K-projectivity of the original integer source is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization CategoryTheory.Abelian
open CategoryTheory.Abelian.Ext CochainComplex.HomComplex
open F2UnitTransferDefect F2TransferDefectMatrices

namespace F2InjectiveResolutionMatrixCoefficients

private instance returnAdditive : G.Additive := by dsimp [G]; infer_instance
private instance returnFaithful : G.Faithful := by dsimp [G]; infer_instance

/-- The vector coefficient object has its original native injective resolution. -/
def resolution : InjectiveResolution (G.obj Z) :=
  Classical.choice ((inferInstance : HasInjectiveResolution (G.obj Z)).out)

/-- This is the actual K-injective integer cochain model of the vector coefficients. -/
abbrev model := injectiveResolutionCochain resolution

/-- The original coefficient object embeds by the native quasi-isomorphic augmentation. -/
def augmentation := injectiveResolutionCochainAugmentation resolution

private instance smallModel :
    HasSmallLocalizedShiftedHom.{1} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ
      ((CochainComplex.singleFunctor C 0).obj X) model := by
  apply (hasSmallLocalizedShiftedHom_iff (HomologicalComplex.quasiIso C (.up ℤ)) ℤ
    DerivedCategory.Q ((CochainComplex.singleFunctor C 0).obj X) model).2
  intro a b
  infer_instance

/-- The first original matrix descends to the actual native resolution. -/
def firstMatrixMap : model ⟶ model :=
  injectiveResolutionCochainMap (G.map beta12) resolution resolution

/-- The second original matrix descends to that same native resolution. -/
def secondMatrixMap : model ⟶ model :=
  injectiveResolutionCochainMap (G.map beta21) resolution resolution

private lemma mapped_beta12_ne_zero : G.map beta12 ≠ 0 := by
  intro h
  apply beta12_ne_zero
  apply G.map_injective
  simpa only [Functor.map_zero] using h

private lemma mapped_beta21_ne_zero : G.map beta21 ≠ 0 := by
  intro h
  apply beta21_ne_zero
  apply G.map_injective
  simpa only [Functor.map_zero] using h

private lemma mapped_beta12_not_isIso : ¬ IsIso (G.map beta12) := by
  intro h
  letI := h
  have hs : G.map beta12 ≫ G.map beta12 = 0 := by
    rw [← G.map_comp, beta12_square, Functor.map_zero]
  apply mapped_beta12_ne_zero
  apply (cancel_epi (G.map beta12)).1
  simpa only [comp_zero] using hs

private lemma mapped_beta21_not_isIso : ¬ IsIso (G.map beta21) := by
  intro h
  letI := h
  have hs : G.map beta21 ≫ G.map beta21 = 0 := by
    rw [← G.map_comp, beta21_square, Functor.map_zero]
  apply mapped_beta21_ne_zero
  apply (cancel_epi (G.map beta21)).1
  simpa only [comp_zero] using hs

/-- Native degree-zero homology detects the noninvertibility of the first coefficient map. -/
lemma firstMatrixMap_not_quasiIso : ¬ QuasiIso firstMatrixMap := by
  intro h
  exact mapped_beta12_not_isIso
    ((injectiveResolutionCochainMap_quasiIso_iff (G.map beta12) resolution resolution).1 h)

/-- Native degree-zero homology detects the noninvertibility of the second coefficient map. -/
lemma secondMatrixMap_not_quasiIso : ¬ QuasiIso secondMatrixMap := by
  intro h
  exact mapped_beta21_not_isIso
    ((injectiveResolutionCochainMap_quasiIso_iff (G.map beta21) resolution resolution).1 h)

private lemma zero_readout :
    (CohomologyClass.mk (0 : Cocycle ((CochainComplex.singleFunctor C 0).obj X)
      model (1 : ℤ))).toShiftedHom =
        (0 : Ext.{0} X (G.obj Z) 1).hom ≫
          (DerivedCategory.Q.map augmentation)⟦(1 : ℤ)⟧' := by
  simp [CohomologyClass.toShiftedHom_mk, ShiftedHom.map]

/-- The original nonzero extension has an actual native cocycle with ordered matrix controls. -/
lemma exists_noncommuting_coefficient_cocycle :
    ∃ z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) model (1 : ℤ),
      (CohomologyClass.mk z).toShiftedHom =
          secondClass.hom ≫ (DerivedCategory.Q.map augmentation)⟦(1 : ℤ)⟧' ∧
        CohomologyClass.mk z ≠ 0 ∧
          CohomologyClass.mk ((z.postcomp firstMatrixMap).postcomp secondMatrixMap) =
            CohomologyClass.mk z ∧
          CohomologyClass.mk ((z.postcomp secondMatrixMap).postcomp firstMatrixMap) = 0 := by
  obtain ⟨z, hz⟩ := exists_injectiveResolution_ext_cocycle resolution 1 secondClass
  have h12 := injectiveResolution_coefficient_cocycle_readout resolution resolution
    (G.map beta12) 1 secondClass z hz
  have h21 := injectiveResolution_coefficient_cocycle_readout resolution resolution
    (G.map beta21) 1 secondClass z hz
  rw [secondClass_beta12] at h12
  rw [secondClass_beta21] at h21
  have h121 := injectiveResolution_coefficient_cocycle_readout resolution resolution
    (G.map beta21) 1 firstClass (z.postcomp firstMatrixMap) h12
  rw [firstClass_beta21] at h121
  have h212 := injectiveResolution_coefficient_cocycle_readout resolution resolution
    (G.map beta12) 1 (0 : Ext.{0} X (G.obj Z) 1) (z.postcomp secondMatrixMap) h21
  simp only [Ext.zero_comp] at h212
  have hne : CohomologyClass.mk z ≠ 0 := by
    intro h
    have hz0 : CohomologyClass.mk z =
        CohomologyClass.mk (0 : Cocycle ((CochainComplex.singleFunctor C 0).obj X)
          model (1 : ℤ)) := by simpa only [CohomologyClass.mk_zero] using h
    exact secondClass_ne_zero ((injectiveResolution_cocycle_class_eq_iff resolution 1
      secondClass 0 z 0 hz zero_readout).1 hz0)
  refine ⟨z, hz, hne, ?_, ?_⟩
  · exact (injectiveResolution_cocycle_class_eq_iff resolution 1 secondClass secondClass
      ((z.postcomp firstMatrixMap).postcomp secondMatrixMap) z h121 hz).2 rfl
  · have hzero := (injectiveResolution_cocycle_class_eq_iff resolution 1
      (0 : Ext.{0} X (G.obj Z) 1) 0
      ((z.postcomp secondMatrixMap).postcomp firstMatrixMap) 0 h212 zero_readout).2 rfl
    simpa only [CohomologyClass.mk_zero] using hzero

end F2InjectiveResolutionMatrixCoefficients
