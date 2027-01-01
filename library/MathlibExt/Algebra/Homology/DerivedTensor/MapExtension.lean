/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.Extend
public import MathlibExt.Algebra.Homology.Embedding.MapExtend

/-!
# Coefficient functors commute with extension

An additive module functor sends zero objects to zero objects. It therefore commutes,
up to the actual degreewise extension identifications, with extension of a nonnegative
chain complex by degree negation. The comparison does not require preservation of homology.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor

variable {R : Type u} [CommRing R]

/-- Extension and any fixed additive coefficient functor commute naturally in the actual
chain complex. This is a complex isomorphism, constructed before localization. -/
def mapExtensionNatIso (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive] :
    ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} R) ⋙
        F.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      F.mapHomologicalComplex (ComplexShape.down ℕ) ⋙
        ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} R) :=
  (CategoryTheory.Functor.mapHomologicalComplexExtendIso F ComplexShape.embeddingDownNat).symm

/-- Applying an actual additive coefficient functor commutes with actual degree-negated
extension. The isomorphism uses the native image-degree maps and zero objects. -/
def mapExtensionIso (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive]
    (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.extend ComplexShape.embeddingDownNat) ≅
      ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).extend
        ComplexShape.embeddingDownNat :=
  (mapExtensionNatIso F).app K

private theorem mapExtensionIso_hom_f
    (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive]
    (K : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) (j : ℤ)
    (h : ComplexShape.embeddingDownNat.f n = j) :
    (mapExtensionIso F K).hom.f j =
      F.map (K.extendXIso ComplexShape.embeddingDownNat h).hom ≫
        (((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).extendXIso
          ComplexShape.embeddingDownNat h).inv := by
  let e := (CategoryTheory.Functor.mapHomologicalComplexExtendIso F ComplexShape.embeddingDownNat).app K
  let d := HomologicalComplex.Hom.isoApp e j
  let r := ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).extendXIso
    ComplexShape.embeddingDownNat h
  let s := F.map (K.extendXIso ComplexShape.embeddingDownNat h).hom
  have hd : d.hom ≫ s = r.hom :=
    CategoryTheory.Functor.mapHomologicalComplexExtendIso_hom_app_f
      F ComplexShape.embeddingDownNat K n j h
  change d.inv = s ≫ r.inv
  apply (cancel_mono r.hom).1
  have h₁ : d.inv ≫ r.hom = d.inv ≫ (d.hom ≫ s) :=
    congrArg (fun t => d.inv ≫ t) hd.symm
  have h₂ : d.inv ≫ (d.hom ≫ s) = s := Iso.inv_hom_id_assoc d s
  have h₃ : (s ≫ r.inv) ≫ r.hom = s :=
    Eq.trans (Category.assoc s r.inv r.hom)
      (Eq.trans (congrArg (fun t => s ≫ t) r.inv_hom_id) (Category.comp_id s))
  exact Eq.trans h₁ (Eq.trans h₂ h₃.symm)

/-- The actual extension comparison respects a coefficient transformation between additive
functors. The equation is checked on actual image-degree maps and zero targets. -/
theorem mapExtensionIso_coefficient_naturality
    {F G : ModuleCat.{u} R ⥤ ModuleCat.{u} R} [F.Additive] [G.Additive]
    (α : F ⟶ G) (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app
        (K.extend ComplexShape.embeddingDownNat) ≫ (mapExtensionIso G K).hom =
      (mapExtensionIso F K).hom ≫ HomologicalComplex.extendMap
        ((NatTrans.mapHomologicalComplex α (ComplexShape.down ℕ)).app K)
        ComplexShape.embeddingDownNat := by
  classical
  apply HomologicalComplex.hom_ext
  intro j
  by_cases hj : ∃ n : ℕ, ComplexShape.embeddingDownNat.f n = j
  · obtain ⟨n, hn⟩ := hj
    change α.app ((K.extend ComplexShape.embeddingDownNat).X j) ≫
        (mapExtensionIso G K).hom.f j =
      (mapExtensionIso F K).hom.f j ≫
        (HomologicalComplex.extendMap
          ((NatTrans.mapHomologicalComplex α (ComplexShape.down ℕ)).app K)
          ComplexShape.embeddingDownNat).f j
    rw [mapExtensionIso_hom_f F K n j hn, mapExtensionIso_hom_f G K n j hn,
      HomologicalComplex.extendMap_f _ ComplexShape.embeddingDownNat hn]
    let e := K.extendXIso ComplexShape.embeddingDownNat hn
    let eF := ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).extendXIso
      ComplexShape.embeddingDownNat hn
    let eG := ((G.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).extendXIso
      ComplexShape.embeddingDownNat hn
    change α.app ((K.extend ComplexShape.embeddingDownNat).X j) ≫ (G.map e.hom ≫ eG.inv) =
      (F.map e.hom ≫ eF.inv) ≫ (eF.hom ≫ α.app (K.X n) ≫ eG.inv)
    calc
      _ = F.map e.hom ≫ α.app (K.X n) ≫ eG.inv :=
        (α.naturality_assoc e.hom eG.inv).symm
      _ = _ := by simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · exact (((G.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).isZero_extend_X
      ComplexShape.embeddingDownNat j (fun n h => hj ⟨n, h⟩)).eq_of_tgt _ _

/-- The extension comparison also respects an actual map of the projective complexes.
No quasi-isomorphism or preservation-of-homology hypothesis is required. -/
theorem mapExtensionIso_object_naturality
    (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive]
    {K L : ChainComplex (ModuleCat.{u} R) ℕ} (φ : K ⟶ L) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat) ≫
      (mapExtensionIso F L).hom =
    (mapExtensionIso F K).hom ≫ HomologicalComplex.extendMap
      ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map φ)
      ComplexShape.embeddingDownNat :=
  (mapExtensionNatIso F).hom.naturality φ

/-- Actual coefficientwise tensoring and extension commute naturally in the coefficient module. -/
def coefficientMapExtensionNatIso (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    (let coefficientComplexFamily {I : Type} (c : ComplexShape I)
         (K : HomologicalComplex (ModuleCat.{u} R) c) :
         ModuleCat.{u} R ⥤ HomologicalComplex (ModuleCat.{u} R) c :=
       {
         obj N := (((curriedTensor (ModuleCat.{u} R)).flip.obj N).mapHomologicalComplex c).obj K
         map g := (NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{u} R)).flip.map g) c).app K
         map_id N := by
           let F := (curriedTensor (ModuleCat.{u} R)).flip
           change (NatTrans.mapHomologicalComplex (F.map (𝟙 N)) c).app K = _
           rw [F.map_id N, NatTrans.mapHomologicalComplex_id c (F.obj N), NatTrans.id_app]
         map_comp g h := by
           rw [Functor.map_comp, NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app]
       }
     coefficientComplexFamily (ComplexShape.up ℤ) (K.extend ComplexShape.embeddingDownNat) ≅
       coefficientComplexFamily (ComplexShape.down ℕ) K ⋙
         ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} R)) :=
  let T := (curriedTensor (ModuleCat.{u} R)).flip
  NatIso.ofComponents
    (fun N => by
      change ((T.obj N).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (K.extend ComplexShape.embeddingDownNat) ≅
        (((T.obj N).mapHomologicalComplex (ComplexShape.down ℕ)).obj K).extend
          ComplexShape.embeddingDownNat
      exact mapExtensionIso (T.obj N) K)
    (fun {N N'} g => by
      let α : T.obj N ⟶ T.obj N' := T.map g
      change (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app
          (K.extend ComplexShape.embeddingDownNat) ≫ (mapExtensionIso (T.obj N') K).hom =
        (mapExtensionIso (T.obj N) K).hom ≫ HomologicalComplex.extendMap
          ((NatTrans.mapHomologicalComplex α (ComplexShape.down ℕ)).app K)
          ComplexShape.embeddingDownNat
      exact mapExtensionIso_coefficient_naturality α K)

end ModuleCat.DerivedTensor
