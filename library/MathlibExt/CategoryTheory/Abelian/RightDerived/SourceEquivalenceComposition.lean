/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.SourceEquivalenceDimension

/-!
# Composition of ordinary right-derived source-equivalence comparisons

For additive source equivalences `V : S ⥤ A`, `U : A ⥤ C` and additive
`F : C ⥤ D`, the comparison for `V ⋙ U` equals the successive comparisons for
`V` and `U`. Both are computed from the same injective resolution and its mapped
resolutions. Their augmentations agree in degree zero, so the identity map on the
common mapped complex identifies the two computing readers. The comparison for
the identity source functor is the identity in every degree.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uS vS uA vA uC vC uD vD

namespace CategoryTheory.Functor

variable {S : Type uS} [Category.{vS} S] [Abelian S] [HasInjectiveResolutions S]
  {A : Type uA} [Category.{vA} A] [Abelian A] [HasInjectiveResolutions A]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

/-- For an additive source equivalence, the resolution-based comparison is the
forward reader for `U ⋙ F` followed by the inverse reader for the mapped resolution. -/
theorem rightDerivedPrecompIsoWithResolution_hom_eq_computing
    (U : A ⥤ C) [U.Additive] [U.IsEquivalence] (F : C ⥤ D) [F.Additive]
    (n : ℕ) {X : A} (I : InjectiveResolution X) :
    (U.rightDerivedPrecompIsoWithResolution F n I).hom =
      (I.isoRightDerivedObj (U ⋙ F) n).hom ≫
        ((U.mapInjectiveResolution I).isoRightDerivedObj F n).inv := by
  have h : (U.rightDerivedPrecompHomologyIso F n I).hom = 𝟙 _ := by
    let H := HomologicalComplex.homologyFunctor D (.up ℕ) n
    change H.map (((Functor.mapHomologicalComplexCompIso (Iso.refl (U ⋙ F))
      (.up ℕ)).app I.cocomplex).inv) = 𝟙 _
    have hχ : (((Functor.mapHomologicalComplexCompIso (Iso.refl (U ⋙ F))
        (.up ℕ)).app I.cocomplex).inv) = 𝟙 _ := by
      ext i
      rfl
    rw [hχ, Functor.map_id]
  simp only [rightDerivedPrecompIsoWithResolution, Iso.trans_hom, Iso.symm_hom,
    h, Category.id_comp]

/-- Computing the comparison for two additive source equivalences at one
resolution gives the composite of the two successive resolution comparisons. -/
theorem rightDerivedPrecompIsoWithResolution_comp_hom
    (V : S ⥤ A) [V.Additive] [V.IsEquivalence]
    (U : A ⥤ C) [U.Additive] [U.IsEquivalence] (F : C ⥤ D) [F.Additive]
    (n : ℕ) {X : S} (I : InjectiveResolution X) :
    ((V ⋙ U).rightDerivedPrecompIsoWithResolution F n I).hom =
      (V.rightDerivedPrecompIsoWithResolution (U ⋙ F) n I).hom ≫
        (U.rightDerivedPrecompIsoWithResolution F n (V.mapInjectiveResolution I)).hom := by
  let J := V.mapInjectiveResolution I
  let K := U.mapInjectiveResolution J
  let L := (V ⋙ U).mapInjectiveResolution I
  have hι : L.ι.f 0 ≫ (𝟙 _ : L.cocomplex ⟶ K.cocomplex).f 0 =
      (𝟙 (U.obj (V.obj X))) ≫ K.ι.f 0 := by
    change L.ι.f 0 ≫ 𝟙 _ = 𝟙 _ ≫ K.ι.f 0
    rw [Category.comp_id, Category.id_comp,
      (V ⋙ U).mapInjectiveResolution_iota_zero I,
      U.mapInjectiveResolution_iota_zero J, V.mapInjectiveResolution_iota_zero I]
  have hn := InjectiveResolution.isoRightDerivedObj_hom_naturality
    (𝟙 (U.obj (V.obj X))) L K (𝟙 _) hι F n
  have hLK : L.isoRightDerivedObj F n = K.isoRightDerivedObj F n := by
    apply Iso.ext
    simpa only [Functor.map_id, Category.id_comp, Category.comp_id] using hn.symm
  rw [rightDerivedPrecompIsoWithResolution_hom_eq_computing (V ⋙ U) F n I,
    rightDerivedPrecompIsoWithResolution_hom_eq_computing V (U ⋙ F) n I,
    rightDerivedPrecompIsoWithResolution_hom_eq_computing U F n J]
  change (I.isoRightDerivedObj ((V ⋙ U) ⋙ F) n).hom ≫
      (L.isoRightDerivedObj F n).inv =
    (I.isoRightDerivedObj ((V ⋙ U) ⋙ F) n).hom ≫ (J.isoRightDerivedObj (U ⋙ F) n).inv ≫
      (J.isoRightDerivedObj (U ⋙ F) n).hom ≫ (K.isoRightDerivedObj F n).inv
  rw [hLK]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The natural comparison for a composite of additive source equivalences
equals the two successive natural comparisons in every degree. -/
theorem rightDerivedPrecompIso_comp_hom
    (V : S ⥤ A) [V.Additive] [V.IsEquivalence]
    (U : A ⥤ C) [U.Additive] [U.IsEquivalence] (F : C ⥤ D) [F.Additive] (n : ℕ) :
    ((V ⋙ U).rightDerivedPrecompIso F n).hom =
      (V.rightDerivedPrecompIso (U ⋙ F) n).hom ≫
        whiskerLeft V (U.rightDerivedPrecompIso F n).hom := by
  ext X
  let I := injectiveResolution X
  let J := V.mapInjectiveResolution I
  change ((V ⋙ U).rightDerivedPrecompIso F n).hom.app X =
    (V.rightDerivedPrecompIso (U ⋙ F) n).hom.app X ≫
      (U.rightDerivedPrecompIso F n).hom.app (V.obj X)
  rw [(V ⋙ U).rightDerivedPrecompIso_hom_app_eq F n I,
    V.rightDerivedPrecompIso_hom_app_eq (U ⋙ F) n I,
    U.rightDerivedPrecompIso_hom_app_eq F n J]
  exact rightDerivedPrecompIsoWithResolution_comp_hom V U F n I

/-- The canonical comparison for the identity source functor is the identity
natural transformation in every degree. -/
theorem rightDerivedPrecompIso_id_hom (F : C ⥤ D) [F.Additive] (n : ℕ) :
    ((𝟭 C).rightDerivedPrecompIso F n).hom = 𝟙 (F.rightDerived n) := by
  ext X
  let I := injectiveResolution X
  let J := (𝟭 C).mapInjectiveResolution I
  have hι : I.ι.f 0 ≫ (𝟙 _ : I.cocomplex ⟶ J.cocomplex).f 0 =
      (𝟙 X) ≫ J.ι.f 0 := by
    change I.ι.f 0 ≫ 𝟙 _ = 𝟙 _ ≫ J.ι.f 0
    rw [Category.comp_id, Category.id_comp, (𝟭 C).mapInjectiveResolution_iota_zero I]
  have hn := InjectiveResolution.isoRightDerivedObj_hom_naturality
    (𝟙 X) I J (𝟙 _) hι F n
  have hIJ : I.isoRightDerivedObj F n = J.isoRightDerivedObj F n := by
    apply Iso.ext
    simpa only [Functor.map_id, Category.id_comp, Category.comp_id] using hn.symm
  rw [(𝟭 C).rightDerivedPrecompIso_hom_app_eq F n I,
    rightDerivedPrecompIsoWithResolution_hom_eq_computing (𝟭 C) F n I]
  change (I.isoRightDerivedObj F n).hom ≫ (J.isoRightDerivedObj F n).inv = 𝟙 _
  simpa only [hIJ] using (J.isoRightDerivedObj F n).hom_inv_id

end CategoryTheory.Functor
