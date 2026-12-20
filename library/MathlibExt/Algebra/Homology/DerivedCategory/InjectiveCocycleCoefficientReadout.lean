/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import MathlibExt.Algebra.Homology.DerivedCategory.ProjectiveCocycleCoefficientReadout

/-!
# Original Ext coefficients in K-injective cocycle models

The native K-injective equivalence supplies an actual cocycle whose derived
readout is an original Ext class followed by a target augmentation. Cochain
maps commuting with coefficient augmentations transport that readout through
Yoneda postcomposition. Quasi-isomorphic target augmentations detect equality;
no projectivity of the original source is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization
open CategoryTheory.Abelian DerivedCategory

namespace CochainComplex.HomComplex.CohomologyClass

universe u v t wE wM wM'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{t} C]

private lemma injectiveDerivedReadout_injective
    {P J : CochainComplex C ℤ} [J.IsKInjective] {n : ℤ}
    [HasSmallLocalizedShiftedHom.{wM}
      (HomologicalComplex.quasiIso C (.up ℤ)) ℤ P J] :
    Function.Injective (toShiftedHom : CohomologyClass P J n → _) := by
  intro x y h
  apply (equivOfIsKInjective (K := P) (L := J) (n := n)).injective
  apply (SmallShiftedHom.equiv (HomologicalComplex.quasiIso C (.up ℤ))
    DerivedCategory.Q).injective
  change SmallShiftedHom.equiv (HomologicalComplex.quasiIso C (.up ℤ))
      DerivedCategory.Q x.toSmallShiftedHom =
    SmallShiftedHom.equiv (HomologicalComplex.quasiIso C (.up ℤ))
      DerivedCategory.Q y.toSmallShiftedHom
  simpa only [equiv_toSmallShiftedHom_eq_toShiftedHom] using h

section OriginalClasses

variable [HasExt.{wE} C] {X Y : C} {J : CochainComplex C ℤ} [J.IsKInjective]
  [HasSmallLocalizedShiftedHom.{wM} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ
    ((CochainComplex.singleFunctor C 0).obj X) J]

/-- A native K-injective target realizes each original Ext class by an actual cocycle. -/
lemma exists_injective_ext_cocycle
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J) (n : ℕ)
    (e : Ext.{wE} X Y n) :
    ∃ z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) J (n : ℤ),
      (mk z).toShiftedHom = e.hom ≫ (DerivedCategory.Q.map j)⟦(n : ℤ)⟧' := by
  let x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) J (n : ℤ) :=
    (equivOfIsKInjective (K := (CochainComplex.singleFunctor C 0).obj X)
      (L := J) (n := (n : ℤ))).symm
        ((SmallShiftedHom.equiv (HomologicalComplex.quasiIso C (.up ℤ))
          DerivedCategory.Q).symm (e.hom ≫ (DerivedCategory.Q.map j)⟦(n : ℤ)⟧'))
  obtain ⟨z, hz⟩ := x.mk_surjective
  refine ⟨z, ?_⟩
  rw [hz, ← equiv_toSmallShiftedHom_eq_toShiftedHom]
  change SmallShiftedHom.equiv (HomologicalComplex.quasiIso C (.up ℤ)) DerivedCategory.Q
    (equivOfIsKInjective x) = _
  simp only [x, Equiv.apply_symm_apply]

/-- A quasi-isomorphic target augmentation reflects equality of the original Ext classes. -/
lemma injective_ext_cocycle_class_eq_iff
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J) [QuasiIso j] (n : ℕ)
    (e e' : Ext.{wE} X Y n)
    (z z' : Cocycle ((CochainComplex.singleFunctor C 0).obj X) J (n : ℤ))
    (hz : (mk z).toShiftedHom = e.hom ≫ (DerivedCategory.Q.map j)⟦(n : ℤ)⟧')
    (hz' : (mk z').toShiftedHom = e'.hom ≫ (DerivedCategory.Q.map j)⟦(n : ℤ)⟧') :
    mk z = mk z' ↔ e = e' := by
  constructor
  · intro h
    have hd := congrArg (fun x => x.toShiftedHom) h
    rw [hz, hz'] at hd
    exact Ext.ext ((cancel_mono ((DerivedCategory.Q.map j)⟦(n : ℤ)⟧')).mp hd)
  · intro h
    apply injectiveDerivedReadout_injective
    rw [hz, hz', h]

end OriginalClasses

section Coefficients

variable [HasExt.{wE} C] {X Y Y' : C} {J J' : CochainComplex C ℤ}

/-- A commuting augmentation square gives the original Yoneda coefficient readout. -/
lemma injective_ext_cocycle_coefficient_readout
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J)
    (j' : (CochainComplex.singleFunctor C 0).obj Y' ⟶ J')
    (f : Y ⟶ Y') (h : J ⟶ J')
    (w : j ≫ h = (CochainComplex.singleFunctor C 0).map f ≫ j')
    (n : ℕ) (e : Ext.{wE} X Y n)
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) J (n : ℤ))
    (hz : (mk z).toShiftedHom = e.hom ≫ (DerivedCategory.Q.map j)⟦(n : ℤ)⟧') :
    (mk (z.postcomp h)).toShiftedHom =
      (e.comp (Ext.mk₀ f) (add_zero n)).hom ≫
        (DerivedCategory.Q.map j')⟦(n : ℤ)⟧' := by
  have hw : DerivedCategory.Q.map j ≫ DerivedCategory.Q.map h =
      (DerivedCategory.singleFunctor C 0).map f ≫ DerivedCategory.Q.map j' := by
    simpa only [Functor.map_comp, DerivedCategory.Q_map_single_map] using
      congrArg (DerivedCategory.Q.map) w
  have hs := congrArg (fun a => (shiftFunctor (DerivedCategory C) (n : ℤ)).map a) hw
  simp only [Functor.map_comp] at hs
  have he : (e.comp (Ext.mk₀ f) (add_zero n)).hom =
      e.hom ≫ ((DerivedCategory.singleFunctor C 0).map f)⟦(n : ℤ)⟧' := by
    simp only [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀]
  rw [cocycle_postcomp_derived_readout, hz, he]
  simp only [Category.assoc]
  rw [hs]

/-- Coefficient transport has an actual cocycle representative in the new K-injective target. -/
lemma exists_injective_ext_coefficient_cocycle [J'.IsKInjective]
    [HasSmallLocalizedShiftedHom.{wM'} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ
      ((CochainComplex.singleFunctor C 0).obj X) J']
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J)
    (j' : (CochainComplex.singleFunctor C 0).obj Y' ⟶ J')
    (f : Y ⟶ Y') (h : J ⟶ J')
    (w : j ≫ h = (CochainComplex.singleFunctor C 0).map f ≫ j')
    (n : ℕ) (e : Ext.{wE} X Y n)
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) J (n : ℤ))
    (hz : (mk z).toShiftedHom = e.hom ≫ (DerivedCategory.Q.map j)⟦(n : ℤ)⟧') :
    ∃ z' : Cocycle ((CochainComplex.singleFunctor C 0).obj X) J' (n : ℤ),
      mk (z.postcomp h) = mk z' ∧
        (mk z').toShiftedHom = (e.comp (Ext.mk₀ f) (add_zero n)).hom ≫
          (DerivedCategory.Q.map j')⟦(n : ℤ)⟧' := by
  obtain ⟨z', hz'⟩ := exists_injective_ext_cocycle j' n (e.comp (Ext.mk₀ f) (add_zero n))
  refine ⟨z', ?_, hz'⟩
  apply injectiveDerivedReadout_injective
  exact (injective_ext_cocycle_coefficient_readout j j' f h w n e z hz).trans hz'.symm

end Coefficients

section ModelHomotopy

variable {P J J' : CochainComplex C ℤ} [J'.IsKInjective] {n : ℤ}
  [HasSmallLocalizedShiftedHom.{wM} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ P J']

/-- Homotopic coefficient maps give the same cocycle class in a K-injective target. -/
lemma injective_cocycle_postcomp_homotopy (z : Cocycle P J n) (h h' : J ⟶ J')
    (hh : Homotopy h h') : mk (z.postcomp h) = mk (z.postcomp h') := by
  apply injectiveDerivedReadout_injective
  simp only [cocycle_postcomp_derived_readout]
  rw [DerivedCategory.Q_map_eq_of_homotopy hh]

end ModelHomotopy

end CochainComplex.HomComplex.CohomologyClass
