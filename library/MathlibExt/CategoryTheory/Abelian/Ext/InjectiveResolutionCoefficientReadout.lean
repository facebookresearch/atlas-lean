/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveResolutionCochainModel
public import MathlibExt.Algebra.Homology.DerivedCategory.InjectiveCocycleCoefficientReadout

/-!
# Coefficient readouts in native injective resolutions

Native injective resolutions supply actual integer cochain cocycles for original
Ext classes. Descended coefficient maps implement Yoneda postcomposition, even
when the coefficient map is noninvertible. Changes of resolution and composition
of coefficient descents respect the same native cocycle classes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization CategoryTheory.Abelian
open CochainComplex.HomComplex

namespace CategoryTheory.Abelian.Ext

universe u v t wE wM wM' wM''

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasDerivedCategory.{t} C] [HasExt.{wE} C]
  {X Y Y' Y'' : C} (I : InjectiveResolution Y) (J : InjectiveResolution Y')
  [HasSmallLocalizedShiftedHom.{wM} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ
    ((CochainComplex.singleFunctor C 0).obj X) (injectiveResolutionCochain I)]
  [HasSmallLocalizedShiftedHom.{wM'} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ
    ((CochainComplex.singleFunctor C 0).obj X) (injectiveResolutionCochain J)]

/-- The actual native resolution realizes every original Ext class by a cocycle. -/
lemma exists_injectiveResolution_ext_cocycle (n : ℕ) (e : Ext.{wE} X Y n) :
    ∃ z : Cocycle ((CochainComplex.singleFunctor C 0).obj X)
      (injectiveResolutionCochain I) (n : ℤ),
      (CohomologyClass.mk z).toShiftedHom =
        e.hom ≫ (DerivedCategory.Q.map (injectiveResolutionCochainAugmentation I))⟦(n : ℤ)⟧' :=
  CohomologyClass.exists_injective_ext_cocycle (injectiveResolutionCochainAugmentation I) n e

/-- Native coefficient descent gives exactly the original Yoneda coefficient readout. -/
lemma injectiveResolution_coefficient_cocycle_readout (f : Y ⟶ Y') (n : ℕ)
    (e : Ext.{wE} X Y n)
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X)
      (injectiveResolutionCochain I) (n : ℤ))
    (hz : (CohomologyClass.mk z).toShiftedHom =
      e.hom ≫ (DerivedCategory.Q.map (injectiveResolutionCochainAugmentation I))⟦(n : ℤ)⟧') :
    (CohomologyClass.mk (z.postcomp (injectiveResolutionCochainMap f I J))).toShiftedHom =
      (e.comp (Ext.mk₀ f) (add_zero n)).hom ≫
        (DerivedCategory.Q.map (injectiveResolutionCochainAugmentation J))⟦(n : ℤ)⟧' :=
  CohomologyClass.injective_ext_cocycle_coefficient_readout
    (injectiveResolutionCochainAugmentation I) (injectiveResolutionCochainAugmentation J)
    f (injectiveResolutionCochainMap f I J) (injectiveResolutionCochainMap_augmentation f I J)
    n e z hz

/-- The native augmentation detects equality of the original Ext classes. -/
lemma injectiveResolution_cocycle_class_eq_iff (n : ℕ) (e e' : Ext.{wE} X Y n)
    (z z' : Cocycle ((CochainComplex.singleFunctor C 0).obj X)
      (injectiveResolutionCochain I) (n : ℤ))
    (hz : (CohomologyClass.mk z).toShiftedHom =
      e.hom ≫ (DerivedCategory.Q.map (injectiveResolutionCochainAugmentation I))⟦(n : ℤ)⟧')
    (hz' : (CohomologyClass.mk z').toShiftedHom =
      e'.hom ≫ (DerivedCategory.Q.map (injectiveResolutionCochainAugmentation I))⟦(n : ℤ)⟧') :
    CohomologyClass.mk z = CohomologyClass.mk z' ↔ e = e' :=
  CohomologyClass.injective_ext_cocycle_class_eq_iff
    (injectiveResolutionCochainAugmentation I) n e e' z z' hz hz'

/-- A second native resolution reads the same original class after identity descent. -/
lemma injectiveResolution_choice_cocycle_readout (I' : InjectiveResolution Y)
    [HasSmallLocalizedShiftedHom.{wM'} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ
      ((CochainComplex.singleFunctor C 0).obj X) (injectiveResolutionCochain I')]
    (n : ℕ) (e : Ext.{wE} X Y n)
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X)
      (injectiveResolutionCochain I) (n : ℤ))
    (hz : (CohomologyClass.mk z).toShiftedHom =
      e.hom ≫ (DerivedCategory.Q.map (injectiveResolutionCochainAugmentation I))⟦(n : ℤ)⟧') :
    (CohomologyClass.mk (z.postcomp (injectiveResolutionCochainMap (𝟙 Y) I I'))).
        toShiftedHom =
      e.hom ≫ (DerivedCategory.Q.map (injectiveResolutionCochainAugmentation I'))⟦(n : ℤ)⟧' := by
  simpa only [Ext.comp_mk₀_id] using
    injectiveResolution_coefficient_cocycle_readout I I' (𝟙 Y) n e z hz

/-- Composition of native coefficient descents gives the same cocycle class. -/
lemma injectiveResolution_coefficient_comp_class
    (K : InjectiveResolution Y'')
    [HasSmallLocalizedShiftedHom.{wM''} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ
      ((CochainComplex.singleFunctor C 0).obj X) (injectiveResolutionCochain K)]
    (f : Y ⟶ Y') (g : Y' ⟶ Y'') (n : ℤ)
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X)
      (injectiveResolutionCochain I) n) :
    CohomologyClass.mk (z.postcomp (injectiveResolutionCochainMap (f ≫ g) I K)) =
      CohomologyClass.mk (z.postcomp
        (injectiveResolutionCochainMap f I J ≫ injectiveResolutionCochainMap g J K)) :=
  CohomologyClass.injective_cocycle_postcomp_homotopy z _ _
    (injectiveResolutionCochainMap_comp_homotopy f g I J K)

end CategoryTheory.Abelian.Ext
