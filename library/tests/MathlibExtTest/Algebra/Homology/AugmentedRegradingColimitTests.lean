/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.AugmentedNormalization
import MathlibExt.Algebra.Homology.ChainComplex.SignedRegradingHomology
import MathlibExt.Algebra.Homology.RootAdjoinedUnderCokernelColimits
import MathlibExt.Algebra.Homology.FiniteSupportConeAugmentation
import MathlibExt.CategoryTheory.Limits.Shapes.BiprodPushoutCorner
import MathlibExt.CategoryTheory.Subobject.FiniteFiltrationSingleGrade
import MathlibExt.CategoryTheory.ExactCategory.KernelOfEpiLift
import MathlibExt.CategoryTheory.Preadditive.SemisimpleExactFunctor
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Data.ZMod.Basic
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Nonzero augmented, regraded and fixed-source colimit coordinates

Reduction from ZMod6 to ZMod2 gives a coaugmentation with value 3 ↦ 1.
An integer chain with differential multiplication by two acquires the value
four under signed regrading. Its signed homology comparison commutes with
cycle quotient maps. The same nonzero complex is the fixed source of a
supported identity-pair colimit. Adjoining that source recovers the correct
carrier and cokernel colimits; forgetting it fails to preserve this coproduct.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex ChainComplex

namespace MathlibExtTest.AugmentedRegradingColimit

private abbrev C := ModuleCat.{0} ℤ
private abbrev N6 : C := ModuleCat.of ℤ (ZMod 6)
private abbrev N2 : C := ModuleCat.of ℤ (ZMod 2)
private def reduction : N6 ⟶ N2 := ModuleCat.ofHom
  ((ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)).toAddMonoidHom.toIntLinearMap)
private def coaugmented : CosimplicialObject.Augmented C where
  left := N6
  right := (CosimplicialObject.const C).obj N2
  hom := (CosimplicialObject.const C).map reduction
private abbrev cochainPresentation :=
  CosimplicialObject.Augmented.cochainCoaugmentationFunctor.obj coaugmented

private lemma coaugmentation_value :
    (cochainPresentation.hom.f 0).hom (3 : ZMod 6) = (1 : ZMod 2) := by
  change reduction.hom (3 : ZMod 6) = (1 : ZMod 2)
  decide

example : (cochainPresentation.hom.f 0).hom (3 : ZMod 6) = (1 : ZMod 2) := coaugmentation_value
example : (cochainPresentation.hom.f 0).hom (3 : ZMod 6) ≠ 0 := by
  intro hz
  exact (by decide : (1 : ZMod 2) ≠ 0) (coaugmentation_value.symm.trans hz)

private def augmented : SimplicialObject.Augmented C where
  left := (SimplicialObject.const C).obj N6
  right := N2
  hom := (SimplicialObject.const C).map reduction
private abbrev normalizedPresentation :=
  SimplicialObject.Augmented.normalizedAugmentationFunctor.obj augmented
private abbrev homologyPresentation :=
  (SimplicialObject.Augmented.homologyAugmentationFunctor 0).obj augmented
private abbrev cohomologyPresentation :=
  (CosimplicialObject.Augmented.cohomologyCoaugmentationFunctor 0).obj coaugmented

private def zeroHomologyCoordinate {c : ComplexShape ℕ} (X : HomologicalComplex C c)
    (hf : (X.sc 0).f = 0) (hg : (X.sc 0).g = 0) : X.homology 0 ≅ X.X 0 :=
  (ShortComplex.HomologyData.ofZeros (X.sc 0) hf hg).left.homologyIso

private lemma zeroHomologyMap {c : ComplexShape ℕ} {X Y : HomologicalComplex C c}
    (f : X ⟶ Y) (hfX : (X.sc 0).f = 0) (hgX : (X.sc 0).g = 0)
    (hfY : (Y.sc 0).f = 0) (hgY : (Y.sc 0).g = 0) :
    (zeroHomologyCoordinate X hfX hgX).inv ≫ HomologicalComplex.homologyMap f 0 ≫
      (zeroHomologyCoordinate Y hfY hgY).hom = f.f 0 := by
  let ψ := (HomologicalComplex.shortComplexFunctor C c 0).map f
  let γ := ShortComplex.HomologyMapData.ofZeros ψ hfX hgX hfY hgY
  change (zeroHomologyCoordinate X hfX hgX).inv ≫ ShortComplex.homologyMap ψ ≫
    (zeroHomologyCoordinate Y hfY hgY).hom = _
  rw [γ.left.homologyMap_eq]
  simp only [zeroHomologyCoordinate, γ, ShortComplex.HomologyMapData.ofZeros,
    ShortComplex.LeftHomologyMapData.ofZeros, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  rfl

private lemma coordinate_conjugate {A B X Y : C} (eX : X ≅ A) (eY : Y ≅ B)
    (f : X ⟶ Y) (g : A ⟶ B) (h : f ≫ eY.hom = eX.hom ≫ g) :
    eX.inv ≫ f ≫ eY.hom = g := by
  calc
    _ = eX.inv ≫ (eX.hom ≫ g) := congrArg (fun k => eX.inv ≫ k) h
    _ = g := by rw [Iso.inv_hom_id_assoc]

private abbrev normalizedComplex (M : C) :=
  CategoryTheory.Abelian.DoldKan.N.obj ((SimplicialObject.const C).obj M)
private def normalizedZeroIso (M : C) : (normalizedComplex M).X 0 ≅ M := by
  change ((⊤ : Subobject M) : C) ≅ M
  exact asIso (⊤ : Subobject M).arrow

private lemma normalized_d10 (M : C) : (normalizedComplex M).d 1 0 = 0 := by
  let inc := AlgebraicTopology.inclusionOfMooreComplexMap ((SimplicialObject.const C).obj M)
  have hd : ((AlgebraicTopology.alternatingFaceMapComplex C).obj
      ((SimplicialObject.const C).obj M)).d 1 0 = 0 := by
    rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d,
      AlgebraicTopology.AlternatingFaceMapComplex.objD, Fin.sum_univ_two]
    change (1 : ℤ) • 𝟙 M + (-1 : ℤ) • 𝟙 M = 0
    simp only [one_smul, neg_smul, add_neg_cancel]
  have hc := inc.comm 1 0
  rw [hd, comp_zero] at hc
  apply (cancel_mono (normalizedZeroIso M).hom).mp
  have hc' := hc.symm
  change (normalizedComplex M).d 1 0 ≫ (normalizedZeroIso M).hom = 0 at hc'
  have hz : (0 : (normalizedComplex M).X 1 ⟶ (normalizedComplex M).X 0) ≫
      (normalizedZeroIso M).hom = 0 := zero_comp
  exact hc'.trans hz.symm

private lemma normalized_d00 (M : C) : (normalizedComplex M).d 0 0 = 0 :=
  (normalizedComplex M).shape 0 0 (by decide)

private lemma normalized_sc_f (M : C) : ((normalizedComplex M).sc 0).f = 0 := by
  have hp : (ComplexShape.down ℕ).prev 0 = 1 :=
    (ComplexShape.down ℕ).prev_eq' (by rfl)
  change (normalizedComplex M).d ((ComplexShape.down ℕ).prev 0) 0 = 0
  rw [hp]
  exact normalized_d10 M

private lemma normalized_sc_g (M : C) : ((normalizedComplex M).sc 0).g = 0 := by
  have hn : (ComplexShape.down ℕ).next 0 = 0 :=
    (ComplexShape.down ℕ).next_eq_self' 0 (by intro j; simp)
  change (normalizedComplex M).d 0 ((ComplexShape.down ℕ).next 0) = 0
  rw [hn]
  exact normalized_d00 M

private def normalizedHomologyIso (M : C) : (normalizedComplex M).homology 0 ≅ M :=
  zeroHomologyCoordinate (normalizedComplex M) (normalized_sc_f M) (normalized_sc_g M) ≪≫
    normalizedZeroIso M

private lemma normalized_zero_naturality :
    (CategoryTheory.Abelian.DoldKan.N.map ((SimplicialObject.const C).map reduction)).f 0 ≫
      (normalizedZeroIso N2).hom = (normalizedZeroIso N6).hom ≫ reduction := by
  have h := (AlgebraicTopology.inclusionOfMooreComplex (A := C)).naturality
    ((SimplicialObject.const C).map reduction)
  have h0 := HomologicalComplex.congr_hom h 0
  have he6 : (normalizedZeroIso N6).hom = (⊤ : Subobject N6).arrow := rfl
  have he2 : (normalizedZeroIso N2).hom = (⊤ : Subobject N2).arrow := rfl
  rw [he6, he2]
  simpa only [HomologicalComplex.comp_f, AlgebraicTopology.inclusionOfMooreComplex_app,
    AlgebraicTopology.inclusionOfMooreComplexMap_f,
    AlgebraicTopology.NormalizedMooreComplex.objX_zero,
    AlgebraicTopology.alternatingFaceMapComplex_map_f] using! h0

private lemma normalized_augmentation_coordinate :
    (normalizedZeroIso N6).inv ≫ normalizedPresentation.hom.f 0 ≫
      (normalizedZeroIso N2).hom = reduction := by
  have hmap : normalizedPresentation.hom = CategoryTheory.Abelian.DoldKan.N.map
      ((SimplicialObject.const C).map reduction) := by
    simpa only [normalizedPresentation] using!
      SimplicialObject.Augmented.normalizedAugmentationFunctor_obj_hom augmented
  have hzero : normalizedPresentation.hom.f 0 ≫ (normalizedZeroIso N2).hom =
      (normalizedZeroIso N6).hom ≫ reduction := by
    exact (congrArg (fun f => f.f 0 ≫ (normalizedZeroIso N2).hom) hmap).trans
      normalized_zero_naturality
  exact coordinate_conjugate _ _ _ _ hzero

example : ((normalizedZeroIso N6).inv ≫ normalizedPresentation.hom.f 0 ≫
    (normalizedZeroIso N2).hom).hom (3 : ZMod 6) = (1 : ZMod 2) := by
  rw [normalized_augmentation_coordinate]
  decide

private lemma homologyPresentation_hom_eq :
    homologyPresentation.hom = HomologicalComplex.homologyMap
      (CategoryTheory.Abelian.DoldKan.N.map ((SimplicialObject.const C).map reduction)) 0 := by
  simp only [homologyPresentation, SimplicialObject.Augmented.homologyAugmentationFunctor,
    Comma.map_obj_hom, Iso.refl_hom, NatTrans.id_app,
    Functor.comp_map]
  rfl

private lemma homology_augmentation_coordinate :
    (normalizedHomologyIso N6).inv ≫ homologyPresentation.hom ≫
      (normalizedHomologyIso N2).hom = reduction := by
  let f : normalizedComplex N6 ⟶ normalizedComplex N2 :=
    CategoryTheory.Abelian.DoldKan.N.map ((SimplicialObject.const C).map reduction)
  have h : (zeroHomologyCoordinate (normalizedComplex N6)
      (normalized_sc_f N6) (normalized_sc_g N6)).inv ≫
      HomologicalComplex.homologyMap f 0 ≫
      (zeroHomologyCoordinate (normalizedComplex N2)
        (normalized_sc_f N2) (normalized_sc_g N2)).hom = f.f 0 :=
    zeroHomologyMap f (normalized_sc_f N6) (normalized_sc_g N6)
      (normalized_sc_f N2) (normalized_sc_g N2)
  rw [homologyPresentation_hom_eq]
  simp only [normalizedHomologyIso, Iso.trans_inv, Iso.trans_hom]
  calc
    _ = (normalizedZeroIso N6).inv ≫
        ((zeroHomologyCoordinate (normalizedComplex N6)
            (normalized_sc_f N6) (normalized_sc_g N6)).inv ≫
          HomologicalComplex.homologyMap f 0 ≫
          (zeroHomologyCoordinate (normalizedComplex N2)
            (normalized_sc_f N2) (normalized_sc_g N2)).hom) ≫
        (normalizedZeroIso N2).hom := by
      simp only [f, Category.assoc]
      rfl
    _ = (normalizedZeroIso N6).inv ≫ f.f 0 ≫ (normalizedZeroIso N2).hom :=
      congrArg (fun k => (normalizedZeroIso N6).inv ≫ k ≫ (normalizedZeroIso N2).hom) h
    _ = reduction := coordinate_conjugate _ _ _ _ normalized_zero_naturality

example : ((normalizedHomologyIso N6).inv ≫ homologyPresentation.hom ≫
    (normalizedHomologyIso N2).hom).hom (3 : ZMod 6) = (1 : ZMod 2) := by
  rw [homology_augmentation_coordinate]
  decide

private abbrev cofaceComplex (M : C) :=
  (AlgebraicTopology.alternatingCofaceMapComplex C).obj ((CosimplicialObject.const C).obj M)
private lemma coface_d00 (M : C) : (cofaceComplex M).d 0 0 = 0 :=
  (cofaceComplex M).shape 0 0 (by decide)
private lemma coface_d01 (M : C) : (cofaceComplex M).d 0 1 = 0 := by
  have hd : (cofaceComplex M).d 0 1 =
      AlgebraicTopology.AlternatingCofaceMapComplex.objD
        ((CosimplicialObject.const C).obj M) 0 := by
    simpa only [Nat.zero_add] using!
      (CochainComplex.of_d (fun _ : ℕ => M)
        (AlgebraicTopology.AlternatingCofaceMapComplex.objD
          ((CosimplicialObject.const C).obj M)) 0)
  rw [hd, AlgebraicTopology.AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
  change (1 : ℤ) • 𝟙 M + (-1 : ℤ) • 𝟙 M = 0
  simp only [one_smul, neg_smul, add_neg_cancel]

private lemma coface_sc_f (M : C) : ((cofaceComplex M).sc 0).f = 0 := by
  have hp : (ComplexShape.up ℕ).prev 0 = 0 :=
    (ComplexShape.up ℕ).prev_eq_self' 0 (by intro j; simp)
  change (cofaceComplex M).d ((ComplexShape.up ℕ).prev 0) 0 = 0
  rw [hp]
  exact coface_d00 M

private lemma coface_sc_g (M : C) : ((cofaceComplex M).sc 0).g = 0 := by
  have hn : (ComplexShape.up ℕ).next 0 = 1 :=
    (ComplexShape.up ℕ).next_eq' (by rfl)
  change (cofaceComplex M).d 0 ((ComplexShape.up ℕ).next 0) = 0
  rw [hn]
  exact coface_d01 M

private def cofaceHomologyIso (M : C) : (cofaceComplex M).homology 0 ≅ M :=
  zeroHomologyCoordinate (cofaceComplex M) (coface_sc_f M) (coface_sc_g M)

private lemma cohomologyPresentation_hom_eq :
    cohomologyPresentation.hom = HomologicalComplex.homologyMap cochainPresentation.hom 0 := by
  have hcochain : cochainPresentation.hom =
      (AlgebraicTopology.alternatingCofaceMapComplex C).map coaugmented.hom := by
    change 𝟙 _ ≫ (AlgebraicTopology.alternatingCofaceMapComplex C).map coaugmented.hom ≫
      𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]
  have hcohomology : cohomologyPresentation.hom = HomologicalComplex.homologyMap
      ((AlgebraicTopology.alternatingCofaceMapComplex C).map coaugmented.hom) 0 := by
    change 𝟙 _ ≫
      ((AlgebraicTopology.alternatingCofaceMapComplex C ⋙
        HomologicalComplex.homologyFunctor C (.up ℕ) 0).map coaugmented.hom) ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]
    rfl
  exact hcohomology.trans (congrArg (fun f => HomologicalComplex.homologyMap f 0) hcochain.symm)


private lemma cohomology_augmentation_coordinate :
    (cofaceHomologyIso N6).inv ≫ cohomologyPresentation.hom ≫
      (cofaceHomologyIso N2).hom = cochainPresentation.hom.f 0 := by
  rw [cohomologyPresentation_hom_eq]
  exact zeroHomologyMap cochainPresentation.hom
    (coface_sc_f N6) (coface_sc_g N6) (coface_sc_f N2) (coface_sc_g N2)

example : ((cofaceHomologyIso N6).inv ≫ cohomologyPresentation.hom ≫
    (cofaceHomologyIso N2).hom).hom (3 : ZMod 6) = (1 : ZMod 2) := by
  rw [cohomology_augmentation_coordinate]
  exact coaugmentation_value

private abbrev twice : N6 ⟶ N6 := (2 : ℤ) • 𝟙 N6
private def K : ChainComplex C ℤ where
  X _ := N6
  d i j := if i = 1 ∧ j = 0 then twice else 0
  shape i j hij := by
    by_cases h : i = 1 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩
      exact (hij (by decide)).elim
    · simp [h]
  d_comp_d' i j k _ _ := by
    by_cases h : i = 1 ∧ j = 0
    · have h' : ¬ (j = 1 ∧ k = 0) := by
        intro hj
        exact (by decide : (0 : ℤ) ≠ 1) (h.2.symm.trans hj.1)
      simp [h]
    · simp [h]

private lemma original_d_value : (K.d 1 0).hom (1 : ZMod 6) = (2 : ZMod 6) := by
  change (if (1 : ℤ) = 1 ∧ (0 : ℤ) = 0 then twice else 0).hom (1 : ZMod 6) = _
  change twice.hom (1 : ZMod 6) = (2 : ZMod 6)
  change (2 : ℤ) • (1 : ZMod 6) = (2 : ZMod 6)
  decide

private lemma regraded_d_value :
    ((signedRegrading K 1).d 0 1).hom (1 : ZMod 6) = (4 : ZMod 6) := by
  change (-(2 : ℤ)) • (1 : ZMod 6) = (4 : ZMod 6)
  decide

example : (K.d 1 0).hom (1 : ZMod 6) = (2 : ZMod 6) ∧
    ((signedRegrading K 1).d 0 1).hom (1 : ZMod 6) = (4 : ZMod 6) :=
  ⟨original_d_value, regraded_d_value⟩

example :
    ((signedRegradingShortComplexIso K 1 0).hom.τ₃).hom (1 : ZMod 6) = (5 : ZMod 6) := by
  change -(1 : ZMod 6) = (5 : ZMod 6)
  decide

example : (signedRegrading K 1).homologyπ 0 ≫ (signedRegradingHomologyIso K 1 0).hom =
    (signedRegradingCyclesIso K 1 0).hom ≫ K.homologyπ 1 :=
  signedRegradingHomologyIso_hom_quotient K 1 0

private lemma fixed_source_nonzero : ¬ IsZero K := by
  intro hz
  have h := congrArg (fun f : K ⟶ K => (f.f 0).hom (1 : ZMod 6))
    (hz.eq_of_src (𝟙 K) (0 : K ⟶ K))
  change (1 : ZMod 6) = 0 at h
  exact (by decide : (1 : ZMod 6) ≠ 0) h

private abbrev identityUnder := supportedUnderIdentity K
private abbrev D := pair identityUnder identityUnder
private abbrev inclusion := (underCokernelNonnegativeProperty K).ι
private def underCocone : Cocone (D ⋙ inclusion) :=
  inclusion.mapCocone (BinaryCofan.mk (𝟙 identityUnder) (𝟙 identityUnder))
private def underColimit : IsColimit underCocone := by
  letI : CreatesColimit D inclusion := createsColimitFullSubcategoryInclusion D
    ((underCokernelNonnegativeProperty K).prop_colimit (D ⋙ inclusion)
      (fun j => (D.obj j).property))
  letI : PreservesColimit D inclusion :=
    preservesColimit_of_createsColimit_and_hasColimit D inclusion
  exact isColimitOfPreserves inclusion (isColimitSupportedUnderIdentityBinaryCofan K)
private def rootCocone : Cocone (rootAdjoinedUnderCokernelDiagram K D) :=
  WithInitial.coconeEquiv.functor.obj underCocone
private def rootColimit : IsColimit rootCocone :=
  (WithInitial.isColimitEquiv (t := underCocone)).symm underColimit

example : IsColimit (rootAdjoinedUnderCokernelCocone K rootColimit) :=
  isColimitRootAdjoinedUnderCokernelCocone K rootColimit

example : IsColimit ((underCokernel K).mapCocone
    (inclusion.mapCocone (rootAdjoinedUnderCokernelCocone K rootColimit))) :=
  isColimitRootAdjoinedUnderCokernelReduction K rootColimit

example : (rootAdjoinedUnderCokernelCocone K rootColimit).pt.obj.hom = 𝟙 K := by
  rw [rootAdjoinedUnderCokernelCocone_hom]
  change (WithInitial.coconeEquiv.functor.obj underCocone).ι.app WithInitial.star = _
  rw [WithInitial.coconeEquiv_functor_obj_ι_app_star]
  rfl

example : ¬ PreservesColimit D (inclusion ⋙ Under.forget K) :=
  bareUnderCokernelCarrier_not_preserves_identityPair K fixed_source_nonzero

section BiproductCorner

private abbrev cornerZ : C := ModuleCat.of ℤ ℤ
private abbrev b : cornerZ ⟶ cornerZ := (2 : ℤ) • 𝟙 cornerZ
private theorem cornerPushout :
    IsPushout (biprod.inr : cornerZ ⟶ cornerZ ⊞ cornerZ) b
      (biprod.map (𝟙 cornerZ) b) (biprod.inr : cornerZ ⟶ cornerZ ⊞ cornerZ) :=
  IsPushout.biprod_inr b cornerZ
private def corner : cornerZ ⊞ cornerZ ⟶ (cornerZ ⊞ cornerZ) ⊞ cornerZ :=
  cornerPushout.biprodInrCorner (biprod.inl : cornerZ ⟶ cornerZ ⊞ cornerZ)
private def cornerRetraction : (cornerZ ⊞ cornerZ) ⊞ cornerZ ⟶ cornerZ ⊞ cornerZ :=
  cornerPushout.biprodInrCornerRetraction (biprod.fst : cornerZ ⊞ cornerZ ⟶ cornerZ)

example : corner ≫ cornerRetraction = 𝟙 (cornerZ ⊞ cornerZ) :=
  cornerPushout.biprodInrCorner_retraction _ _ (by simp)

example : (biprod.inr : cornerZ ⟶ cornerZ ⊞ cornerZ) ≫ corner ≫
    (biprod.snd : (cornerZ ⊞ cornerZ) ⊞ cornerZ ⟶ cornerZ) = 𝟙 cornerZ := by
  have hnew : (biprod.inr : cornerZ ⟶ cornerZ ⊞ cornerZ) ≫ corner =
      (biprod.inr : cornerZ ⟶ (cornerZ ⊞ cornerZ) ⊞ cornerZ) :=
    cornerPushout.inNew_biprodInrCorner (biprod.inl : cornerZ ⟶ cornerZ ⊞ cornerZ)
  calc
    _ = ((biprod.inr : cornerZ ⟶ cornerZ ⊞ cornerZ) ≫ corner) ≫ biprod.snd :=
      (Category.assoc _ _ _).symm
    _ = (biprod.inr : cornerZ ⟶ (cornerZ ⊞ cornerZ) ⊞ cornerZ) ≫ biprod.snd :=
      congrArg (fun f => f ≫ biprod.snd) hnew
    _ = 𝟙 cornerZ := biprod.inr_snd

example : biprod.map (𝟙 cornerZ) b ≫ (cornerPushout.biprodInrIso).hom =
    biprod.map (𝟙 cornerZ) b :=
  cornerPushout.inOld_biprodInrIso_hom

end BiproductCorner

section SingleGrade

private abbrev gradeZ : C := ModuleCat.of ℤ ℤ
private def concentratedFiltration (n : ℤ) (p : ℤ) : Subobject gradeZ :=
  if p ≤ n then ⊤ else ⊥

private lemma concentrated_antitone (n : ℤ) : Antitone (concentratedFiltration n) := by
  intro p q hpq
  by_cases hq : q ≤ n
  · have hp : p ≤ n := le_trans hpq hq
    simp [concentratedFiltration, hp, hq]
  · simp [concentratedFiltration, hq]

private lemma other_grades_zero (n p : ℤ) (hp : p ≠ n) :
    IsZero (cokernel (Subobject.ofLE (concentratedFiltration n (p + 1))
      (concentratedFiltration n p) (concentrated_antitone n (by omega)))) := by
  have heq : concentratedFiltration n (p + 1) = concentratedFiltration n p := by
    by_cases h : p ≤ n
    · have h' : p + 1 ≤ n := by omega
      simp only [concentratedFiltration, ite_eq_left h, ite_eq_left h']
    · have h' : ¬ p + 1 ≤ n := by omega
      simp only [concentratedFiltration, ite_eq_right h, ite_eq_right h']
  let e := Subobject.isoOfEq (concentratedFiltration n (p + 1))
    (concentratedFiltration n p) heq
  have : IsIso (Subobject.ofLE (concentratedFiltration n (p + 1))
      (concentratedFiltration n p) (concentrated_antitone n (by omega))) := by
    change IsIso e.hom
    infer_instance
  exact isZero_cokernel_of_epi _

private def singleGradeIso (n : ℕ) :
    cokernel (Subobject.ofLE (concentratedFiltration (n : ℤ) ((n : ℤ) + 1))
      (concentratedFiltration (n : ℤ) n) (concentrated_antitone n (by omega))) ≅ gradeZ :=
  Subobject.finiteFiltrationSingleGradeIso (concentratedFiltration n)
    (concentrated_antitone n) n (by simp [concentratedFiltration])
    (by simp [concentratedFiltration]) n (other_grades_zero n)

example :
    cokernel.π (Subobject.ofLE (concentratedFiltration 0 1) (concentratedFiltration 0 0)
      (concentrated_antitone 0 (by omega))) ≫ (singleGradeIso 0).hom =
    (concentratedFiltration 0 0).arrow :=
  Subobject.finiteFiltrationSingleGradeIso_π (concentratedFiltration 0)
    (concentrated_antitone 0) 0 (by simp [concentratedFiltration])
    (by simp [concentratedFiltration]) 0 (other_grades_zero 0)

example :
    cokernel.π (Subobject.ofLE (concentratedFiltration 1 2) (concentratedFiltration 1 1)
      (concentrated_antitone 1 (by omega))) ≫ (singleGradeIso 1).hom =
    (concentratedFiltration 1 1).arrow :=
  Subobject.finiteFiltrationSingleGradeIso_π (concentratedFiltration 1)
    (concentrated_antitone 1) 1 (by simp [concentratedFiltration])
    (by simp [concentratedFiltration]) 1 (other_grades_zero 1)

end SingleGrade

section KernelLift

private abbrev kernelZ : C := ModuleCat.of ℤ ℤ
private abbrev idFunctor : C ⥤ C := 𝟭 C
local instance : idFunctor.ReflectsAdmissibleExact :=
  { reflects_admissibleExact := fun _ h => h }
private theorem idKernelClosure {U V : C} (f : U ⟶ V) [Epi f] :
    idFunctor.essImage U → idFunctor.essImage V → idFunctor.essImage (kernel f) :=
  fun _ _ => ⟨kernel f, ⟨Iso.refl _⟩⟩
private def liftedKernel :=
  idFunctor.kernelLiftOfEpi idKernelClosure (biprod.fst : kernelZ ⊞ kernelZ ⟶ kernelZ)
private def secondKernelLift : kernelZ ⟶ liftedKernel.K :=
  liftedKernel.mappedIsLimit.lift
    (KernelFork.ofι (biprod.inr : kernelZ ⟶ kernelZ ⊞ kernelZ) (by simp))

private lemma secondKernelLift_inclusion :
    secondKernelLift ≫ liftedKernel.ι = (biprod.inr : kernelZ ⟶ kernelZ ⊞ kernelZ) := by
  exact liftedKernel.mappedIsLimit.fac
    (KernelFork.ofι (biprod.inr : kernelZ ⟶ kernelZ ⊞ kernelZ) (by simp)) WalkingParallelPair.zero

example : secondKernelLift ≫ liftedKernel.ι ≫ biprod.snd = 𝟙 kernelZ := by
  calc
    _ = (secondKernelLift ≫ liftedKernel.ι) ≫ biprod.snd := (Category.assoc _ _ _).symm
    _ = (biprod.inr : kernelZ ⟶ kernelZ ⊞ kernelZ) ≫ biprod.snd :=
      congrArg (fun f => f ≫ biprod.snd) secondKernelLift_inclusion
    _ = 𝟙 kernelZ := biprod.inr_snd

example : (liftedKernel.shortComplex.map idFunctor).ShortExact :=
  liftedKernel.mappedShortExact

private def sourceKernelSection : kernelZ ⟶ liftedKernel.K :=
  liftedKernel.isLimit.lift
    (KernelFork.ofι (biprod.inr : kernelZ ⟶ kernelZ ⊞ kernelZ) (by simp))
private lemma sourceKernelSection_inclusion : sourceKernelSection ≫ liftedKernel.ι =
    (biprod.inr : kernelZ ⟶ kernelZ ⊞ kernelZ) :=
  Fork.IsLimit.lift_ι (t := KernelFork.ofι
    (biprod.inr : kernelZ ⟶ kernelZ ⊞ kernelZ) (by simp)) liftedKernel.isLimit

example : sourceKernelSection = secondKernelLift :=
  Fork.IsLimit.hom_ext liftedKernel.isLimit
    (sourceKernelSection_inclusion.trans secondKernelLift_inclusion.symm)

private def tripleKernel : kernelZ ⟶ kernelZ := (3 : ℤ) • 𝟙 kernelZ
private def tripleFirst : kernelZ ⊞ kernelZ ⟶ kernelZ := biprod.fst ≫ tripleKernel
private lemma tripleFirst_zero : liftedKernel.ι ≫ tripleFirst = 0 := by
  rw [tripleFirst, ← Category.assoc, liftedKernel.zero, zero_comp]
private def sourceCokernelTriple : kernelZ ⟶ kernelZ :=
  liftedKernel.isColimit.desc (CokernelCofork.ofπ tripleFirst tripleFirst_zero)
private lemma sourceCokernelTriple_eq : sourceCokernelTriple = tripleKernel := by
  apply Cofork.IsColimit.hom_ext liftedKernel.isColimit
  exact Cofork.IsColimit.π_desc
    (t := CokernelCofork.ofπ tripleFirst tripleFirst_zero) liftedKernel.isColimit

example : sourceCokernelTriple.hom (1 : ℤ) = (3 : ℤ) := by
  rw [sourceCokernelTriple_eq]
  change ((3 : ℤ) • (𝟙 kernelZ : kernelZ ⟶ kernelZ)).hom (1 : ℤ) = 3
  simp only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply]
  decide

end KernelLift

section RationalConeAndExactness

private abbrev QCat := ModuleCat.{0} ℚ
private abbrev Q : QCat := ModuleCat.of ℚ ℚ
local instance : ∀ X : QCat, Projective X := fun X =>
  ModuleCat.projective_of_free (Module.Free.chooseBasis ℚ X)
private abbrev forgetQ : QCat ⥤ AddCommGrpCat := forget₂ QCat AddCommGrpCat

example : PreservesFiniteLimits forgetQ ∧ PreservesFiniteColimits forgetQ :=
  additive_preservesFiniteLimits_and_finiteColimits_of_allProjective forgetQ

private abbrev singleQ : CochainComplex QCat ℤ :=
  (HomologicalComplex.single QCat (.up ℤ) 0).obj Q
private abbrev zeroMap : singleQ ⟶ singleQ := 0
private abbrev identityQ : QCat ⥤ QCat := 𝟭 QCat
private abbrev mappedQ := (identityQ.mapHomologicalComplex (.up ℤ)).obj singleQ
private abbrev beta : mappedQ ⟶ mappedQ := 𝟙 mappedQ
private def zeroHomotopy :
    Homotopy ((identityQ.mapHomologicalComplex (.up ℤ)).map zeroMap ≫ beta) 0 :=
  Homotopy.ofEq (by rw [Functor.map_zero, zero_comp])

private lemma zeroHomotopy_hom (i j : ℤ) : zeroHomotopy.hom i j = 0 := rfl

private def coneAugmentation :=
  CochainComplex.mappingCone.mappedAugmentation zeroMap identityQ beta zeroHomotopy

example : coneAugmentation.f 0 =
    identityQ.map ((CochainComplex.mappingCone.snd zeroMap).v 0 0 (add_zero 0)) := by
  have h := CochainComplex.mappingCone.mappedAugmentation_f
    zeroMap identityQ beta zeroHomotopy 0
  change coneAugmentation.f 0 =
    identityQ.map ((CochainComplex.mappingCone.fst zeroMap).1.v 0 1 rfl) ≫
        zeroHomotopy.hom 1 0 +
      identityQ.map ((CochainComplex.mappingCone.snd zeroMap).v 0 0 (add_zero 0)) ≫ beta.f 0
    at h
  rw [zeroHomotopy_hom, comp_zero, zero_add] at h
  have hbeta : beta.f 0 = 𝟙 (mappedQ.X 0) := rfl
  rw [hbeta] at h
  let s : ((identityQ.mapHomologicalComplex (.up ℤ)).obj
      (CochainComplex.mappingCone zeroMap)).X 0 ⟶ mappedQ.X 0 :=
    identityQ.map ((CochainComplex.mappingCone.snd zeroMap).v 0 0 (add_zero 0))
  change coneAugmentation.f 0 = s ≫ 𝟙 (mappedQ.X 0) at h
  exact h.trans (Category.comp_id s)

example : (identityQ.mapHomologicalComplex (.up ℤ)).map
    (CochainComplex.mappingCone.inr zeroMap) ≫ coneAugmentation = 𝟙 mappedQ :=
  CochainComplex.mappingCone.mapped_inr_comp_mappedAugmentation
    zeroMap identityQ beta zeroHomotopy

private lemma singleQ_above (j : ℤ) (hj : 0 < j) : IsZero (singleQ.X j) :=
  HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 Q j (by omega)

example : CochainComplex.IsKProjective
    ((identityQ.mapHomologicalComplex (.up ℤ)).obj (CochainComplex.mappingCone zeroMap)) :=
  CochainComplex.mappingCone.mappedCone_isKProjective_of_boundedAbove zeroMap identityQ
    0 0 singleQ_above singleQ_above (fun _ => inferInstance) (fun _ => inferInstance)

end RationalConeAndExactness

end MathlibExtTest.AugmentedRegradingColimit
