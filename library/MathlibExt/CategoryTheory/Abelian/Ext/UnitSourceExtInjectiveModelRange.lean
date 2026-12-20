/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.UnitSourceExtInjectiveModelReadout

/-!
# Transfer images in native K-injective cochain models

Quasi-isomorphic augmentations identify the original Ext classes with their
derived cochain readouts. The actual unit-model class map therefore has the same
image and the same injectivity criterion as the original source-unit Ext transfer.
These criteria use the chosen original K-injective models and the native Ext
equivalence. The exact return functor need not preserve K-injective objects.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization
open CochainComplex.HomComplex

namespace CategoryTheory.Abelian.Ext

universe u v t w uC uD vC vD tC tD wC wD wMC wMD

private lemma modelReadout_injective
    {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{t} A]
    {K L : CochainComplex A ℤ} [L.IsKInjective] {n : ℤ}
    [HasSmallLocalizedShiftedHom.{w}
      (HomologicalComplex.quasiIso A (.up ℤ)) ℤ K L] :
    Function.Injective (CohomologyClass.toShiftedHom : CohomologyClass K L n → _) := by
  intro x y h
  apply (CohomologyClass.equivOfIsKInjective (K := K) (L := L) (n := n)).injective
  apply (SmallShiftedHom.equiv (HomologicalComplex.quasiIso A (.up ℤ))
    DerivedCategory.Q).injective
  change SmallShiftedHom.equiv (HomologicalComplex.quasiIso A (.up ℤ))
      DerivedCategory.Q x.toSmallShiftedHom =
    SmallShiftedHom.equiv (HomologicalComplex.quasiIso A (.up ℤ))
      DerivedCategory.Q y.toSmallShiftedHom
  simpa only [CohomologyClass.equiv_toSmallShiftedHom_eq_toShiftedHom] using h

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{tC} C] [HasDerivedCategory.{tD} D]
  [HasExt.{wC} C] [HasExt.{wD} D]
  (F : C ⥤ D) (G : D ⥤ C) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (η : 𝟭 C ⟶ F ⋙ G)
  {X Y : C} {Z : D} {I : CochainComplex D ℤ} [I.IsKInjective]
  {J : CochainComplex C ℤ} [J.IsKInjective]
  [HasSmallLocalizedShiftedHom.{wMD} (HomologicalComplex.quasiIso D (.up ℤ)) ℤ
    ((CochainComplex.singleFunctor D 0).obj (F.obj X)) I]

private lemma exists_originalExt_of_injectiveModelClass
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i] (n : ℕ)
    (x : CohomologyClass ((CochainComplex.singleFunctor D 0).obj (F.obj X)) I (n : ℤ)) :
    ∃ a : Ext.{wD} (F.obj X) Z n,
      x.toShiftedHom = a.hom ≫ (DerivedCategory.Q.map i)⟦(n : ℤ)⟧' := by
  let a : Ext.{wD} (F.obj X) Z n :=
    Ext.homEquiv.symm
      (x.toShiftedHom ≫ inv ((DerivedCategory.Q.map i)⟦(n : ℤ)⟧'))
  refine ⟨a, ?_⟩
  change x.toShiftedHom = Ext.homEquiv a ≫ (DerivedCategory.Q.map i)⟦(n : ℤ)⟧'
  simp only [a, Equiv.apply_symm_apply, Category.assoc, IsIso.inv_hom_id, comp_id]

/-- Every original class readout gives the corresponding transferred model readout. -/
lemma injectiveUnitModelClassMap_original_readout
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J)
    (r : G.obj Z ⟶ Y) (n : ℕ) (a : Ext.{wD} (F.obj X) Z n)
    (x : CohomologyClass ((CochainComplex.singleFunctor D 0).obj (F.obj X)) I (n : ℤ))
    (hx : x.toShiftedHom = a.hom ≫ (DerivedCategory.Q.map i)⟦(n : ℤ)⟧') :
    (injectiveUnitModelClassMap F G η i j r (n : ℤ) x).toShiftedHom =
      (unitSourceExtTransfer F G η r n a).hom ≫
        (DerivedCategory.Q.map j)⟦(n : ℤ)⟧' := by
  obtain ⟨f, hf, hmap⟩ := exists_injectiveUnitModelCocycle_original F G η i j r n a
  have hxf : x = CohomologyClass.mk f :=
    modelReadout_injective (hx.trans hf.symm)
  rw [hxf, injectiveUnitModelClassMap_mk]
  exact hmap

section FaithfulTarget

variable [HasSmallLocalizedShiftedHom.{wMC} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ
  ((CochainComplex.singleFunctor C 0).obj X) J]

/-- Equality after the model class map is exactly equality after the Ext transfer. -/
lemma injectiveUnitModelClassMap_eq_iff_transfer_eq
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J) [QuasiIso j]
    (r : G.obj Z ⟶ Y) (n : ℕ) (a b : Ext.{wD} (F.obj X) Z n)
    (x x' : CohomologyClass ((CochainComplex.singleFunctor D 0).obj (F.obj X)) I (n : ℤ))
    (hx : x.toShiftedHom = a.hom ≫ (DerivedCategory.Q.map i)⟦(n : ℤ)⟧')
    (hx' : x'.toShiftedHom = b.hom ≫ (DerivedCategory.Q.map i)⟦(n : ℤ)⟧') :
    injectiveUnitModelClassMap F G η i j r (n : ℤ) x =
        injectiveUnitModelClassMap F G η i j r (n : ℤ) x' ↔
      unitSourceExtTransfer F G η r n a = unitSourceExtTransfer F G η r n b := by
  have ha := injectiveUnitModelClassMap_original_readout F G η i j r n a x hx
  have hb := injectiveUnitModelClassMap_original_readout F G η i j r n b x' hx'
  constructor
  · intro h
    have hh := congrArg (fun y => y.toShiftedHom) h
    rw [ha, hb] at hh
    exact Ext.ext ((cancel_mono ((DerivedCategory.Q.map j)⟦(n : ℤ)⟧')).mp hh)
  · intro h
    apply modelReadout_injective
    rw [ha, hb, h]

/-- A target model class belongs to the model image iff its original Ext class lifts. -/
lemma injectiveUnitModelClassMap_range_iff_transfer_range
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J) [QuasiIso j]
    (r : G.obj Z ⟶ Y) (n : ℕ) (b : Ext.{wC} X Y n)
    (y : CohomologyClass ((CochainComplex.singleFunctor C 0).obj X) J (n : ℤ))
    (hy : y.toShiftedHom = b.hom ≫ (DerivedCategory.Q.map j)⟦(n : ℤ)⟧') :
    y ∈ (injectiveUnitModelClassMap F G η i j r (n : ℤ)).range ↔
      b ∈ (unitSourceExtTransfer F G η r n).range := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨a, ha⟩ := exists_originalExt_of_injectiveModelClass F i n x
    have hmap := injectiveUnitModelClassMap_original_readout F G η i j r n a x ha
    refine ⟨a, Ext.ext ?_⟩
    apply (cancel_mono ((DerivedCategory.Q.map j)⟦(n : ℤ)⟧')).mp
    calc
      _ = (injectiveUnitModelClassMap F G η i j r (n : ℤ) x).toShiftedHom := hmap.symm
      _ = y.toShiftedHom := congrArg (fun z => z.toShiftedHom) hx
      _ = _ := hy
  · rintro ⟨a, ha⟩
    obtain ⟨f, hf, hmap⟩ := exists_injectiveUnitModelCocycle_original F G η i j r n a
    refine ⟨CohomologyClass.mk f, ?_⟩
    apply modelReadout_injective
    rw [injectiveUnitModelClassMap_mk]
    exact hmap.trans ((congrArg
      (fun e : Ext.{wC} X Y n => e.hom ≫ (DerivedCategory.Q.map j)⟦(n : ℤ)⟧') ha).
        trans hy.symm)

/-- The model class map is injective exactly when the original Ext transfer is injective. -/
lemma injectiveUnitModelClassMap_injective_iff_transfer_injective
    (i : (CochainComplex.singleFunctor D 0).obj Z ⟶ I) [QuasiIso i]
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J) [QuasiIso j]
    (r : G.obj Z ⟶ Y) (n : ℕ) :
    Function.Injective (injectiveUnitModelClassMap F G η i j r (n : ℤ)) ↔
      Function.Injective (unitSourceExtTransfer F G η r n) := by
  constructor
  · intro h a b hab
    obtain ⟨f, hf, hmap⟩ := exists_injectiveUnitModelCocycle_original F G η i j r n a
    obtain ⟨f', hf', hmap'⟩ := exists_injectiveUnitModelCocycle_original F G η i j r n b
    have hc := (injectiveUnitModelClassMap_eq_iff_transfer_eq F G η i j r n a b
      (CohomologyClass.mk f) (CohomologyClass.mk f') hf hf').2 hab
    have hs := congrArg (fun x => x.toShiftedHom) (h hc)
    rw [hf, hf'] at hs
    exact Ext.ext ((cancel_mono ((DerivedCategory.Q.map i)⟦(n : ℤ)⟧')).mp hs)
  · intro h x x' hxx'
    obtain ⟨a, ha⟩ := exists_originalExt_of_injectiveModelClass F i n x
    obtain ⟨b, hb⟩ := exists_originalExt_of_injectiveModelClass F i n x'
    have hab := h ((injectiveUnitModelClassMap_eq_iff_transfer_eq F G η i j r n a b
      x x' ha hb).1 hxx')
    apply modelReadout_injective
    rw [ha, hb, hab]

end FaithfulTarget

end CategoryTheory.Abelian.Ext
