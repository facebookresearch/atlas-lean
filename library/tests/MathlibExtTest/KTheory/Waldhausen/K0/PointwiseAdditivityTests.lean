/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExtTest.KTheory.Waldhausen.K0.BasicTests
import Mathlib.CategoryTheory.Limits.Comma
import MathlibExt.CategoryTheory.Waldhausen.ArrowPushout
import MathlibExt.KTheory.Waldhausen.K0.PointwiseAdditivity

/-! # Pointwise additivity on rational arrows

The target-only arrow embeds into the given arrow and has the source-only
arrow as its cofiber. At the identity of the rational line this cofiber
sequence does not split, though both endpoint dimensions are additive. The
rational Waldhausen structure and dimension lift are those of `BasicTests`.
-/

open CategoryTheory Limits ZeroObject Waldhausen WaldhausenKTheory

namespace MathlibExtTest.WaldhausenK0

noncomputable section

attribute [local instance] instWaldhausenCategoryWithoutGluingVect

local instance : HasZeroObject (Arrow Vect) := arrowHasZeroObject Vect

private theorem left_zero {X : Arrow Vect} (h : IsZero X) : IsZero X.left :=
  (isZero_zero Vect).of_iso
    ((Arrow.leftFunc : Arrow Vect ⥤ Vect).mapIso (h.iso (arrowZero_isZero Vect)))

private theorem right_zero {X : Arrow Vect} (h : IsZero X) : IsZero X.right :=
  (isZero_zero Vect).of_iso
    ((Arrow.rightFunc : Arrow Vect ⥤ Vect).mapIso (h.iso (arrowZero_isZero Vect)))

local instance : WaldhausenCategoryWithoutGluing (Arrow Vect) where
  cofibrations := arrowCofibrations Vect
  weakEquivalences := arrowWeakEquivalences Vect
  cofibrations_isMultiplicative := inferInstance
  cofibrations_respectsIso := inferInstance
  weakEquivalences_isMultiplicative := inferInstance
  weakEquivalences_respectsIso := inferInstance
  zero_isCofibration _ f := ⟨
    mono_of_source_iso_zero f.left (left_zero (isZero_zero _)).isoZero,
    mono_of_source_iso_zero f.right (right_zero (isZero_zero _)).isoZero⟩
  cofibration_pushout i hi _ g :=
    let P := ArrowPushoutPresentation.ofPointwiseCofibration i g hi
    ⟨P.apex, P.inl, P.inr, P.isPushout, P.inl_cofibration⟩

private def targetOnly : Arrow Vect ⥤ Arrow Vect where
  obj X := Arrow.mk (0 : (0 : Vect) ⟶ X.right)
  map f := Arrow.homMk (𝟙 _) f.right (by simp)
  map_id _ := Arrow.hom_ext _ _ rfl rfl
  map_comp _ _ := Arrow.hom_ext _ _ (Category.id_comp _).symm rfl

private def sourceOnly : Arrow Vect ⥤ Arrow Vect where
  obj X := Arrow.mk (0 : X.left ⟶ (0 : Vect))
  map f := Arrow.homMk f.left (𝟙 _) (by simp)
  map_id _ := Arrow.hom_ext _ _ rfl rfl
  map_comp _ _ := Arrow.hom_ext _ _ rfl (Category.id_comp _).symm

private theorem arrow_isZero {X : Arrow Vect} (hl : IsZero X.left) (hr : IsZero X.right) :
    IsZero X :=
  (arrowZero_isZero Vect).of_iso (Arrow.isoMk hl.isoZero hr.isoZero (hl.eq_of_src _ _))

private theorem targetOnly_exact : targetOnly.IsWaldhausenExact where
  map_isZero {X} h := arrow_isZero (isZero_zero _) (right_zero (X := X) h)
  map_cofibration _ hf := ⟨by change Mono (𝟙 (0 : Vect)); infer_instance, hf.2⟩
  map_weakEquivalence _ hf := ⟨by change IsIso (𝟙 (0 : Vect)); infer_instance, hf.2⟩
  map_pushout i f l r hi hp := by
    let P : ArrowPushoutPresentation Vect (targetOnly.map i) (targetOnly.map f) :=
      { apex := targetOnly.obj _
        inl := targetOnly.map l
        inr := targetOnly.map r
        isPushout_left := (Functor.IsWaldhausenExact.constantZero (Arrow Vect) Vect).map_pushout
          i f l r hi hp
        isPushout_right := (Arrow.rightFunc : Arrow Vect ⥤ Vect).map_isPushout hp
        inl_cofibration := ⟨by change Mono (𝟙 (0 : Vect)); infer_instance,
          (show IsCofibration l.right from
            MorphismProperty.IsStableUnderCobaseChange.of_isPushout
              ((Arrow.rightFunc : Arrow Vect ⥤ Vect).map_isPushout hp) hi.2)⟩ }
    exact P.isPushout

private theorem sourceOnly_exact : sourceOnly.IsWaldhausenExact where
  map_isZero {X} h := arrow_isZero (left_zero (X := X) h) (isZero_zero _)
  map_cofibration _ hf := ⟨hf.1, by change Mono (𝟙 (0 : Vect)); infer_instance⟩
  map_weakEquivalence _ hf := ⟨hf.1, by change IsIso (𝟙 (0 : Vect)); infer_instance⟩
  map_pushout i f l r hi hp := by
    let P : ArrowPushoutPresentation Vect (sourceOnly.map i) (sourceOnly.map f) :=
      { apex := sourceOnly.obj _
        inl := sourceOnly.map l
        inr := sourceOnly.map r
        isPushout_left := (Arrow.leftFunc : Arrow Vect ⥤ Vect).map_isPushout hp
        isPushout_right := (Functor.IsWaldhausenExact.constantZero (Arrow Vect) Vect).map_pushout
          i f l r hi hp
        inl_cofibration := ⟨(show IsCofibration l.left from
          MorphismProperty.IsStableUnderCobaseChange.of_isPushout
            ((Arrow.leftFunc : Arrow Vect ⥤ Vect).map_isPushout hp) hi.1),
          by change Mono (𝟙 (0 : Vect)); infer_instance⟩ }
    exact P.isPushout

private def intoArrow : targetOnly ⟶ 𝟭 (Arrow Vect) where
  app X := Arrow.homMk 0 (𝟙 _) (by
    change (0 : (0 : Vect) ⟶ X.left) ≫ X.hom = 0 ≫ 𝟙 X.right
    simp)
  naturality X Y f := by
    apply Arrow.hom_ext
    · change (𝟙 (0 : Vect)) ≫ (0 : (0 : Vect) ⟶ Y.left) = 0 ≫ f.left
      simp
    · change f.right ≫ 𝟙 Y.right = 𝟙 X.right ≫ f.right
      simp

private def outOfArrow : 𝟭 (Arrow Vect) ⟶ sourceOnly where
  app X := Arrow.homMk (𝟙 _) 0 (by
    change 𝟙 X.left ≫ (0 : X.left ⟶ (0 : Vect)) = X.hom ≫ 0
    simp)
  naturality X Y f := by
    apply Arrow.hom_ext
    · change f.left ≫ 𝟙 Y.left = 𝟙 X.left ≫ f.left
      simp
    · change f.right ≫ (0 : Y.right ⟶ (0 : Vect)) = 0 ≫ 𝟙 (0 : Vect)
      simp

private theorem pointwiseCofiber (X : Arrow Vect) :
    IsCofibrationSequence (intoArrow.app X) (outOfArrow.app X) := by
  let Z := arrowZero Vect
  let f : targetOnly.obj X ⟶ Z := Arrow.homMk (𝟙 _) 0 (by
    exact (isZero_zero Vect).eq_of_src _ _)
  let l : Z ⟶ sourceOnly.obj X := Arrow.homMk 0 (𝟙 _) (by
    exact (isZero_zero Vect).eq_of_tgt _ _)
  let P : ArrowPushoutPresentation Vect (intoArrow.app X) f :=
    { apex := sourceOnly.obj X
      inl := l
      inr := outOfArrow.app X
      isPushout_left := IsPushout.of_id_fst (f := (0 : (0 : Vect) ⟶ X.left))
      isPushout_right := (IsPushout.of_id_fst (f := (0 : X.right ⟶ (0 : Vect)))).flip
      inl_cofibration := ⟨mono_of_source_iso_zero l.left (Iso.refl _), by
        change Mono (𝟙 (0 : Vect))
        infer_instance⟩ }
  let e := (arrowZero_isZero Vect).isoZero
  refine ⟨⟨mono_of_source_iso_zero (intoArrow.app X).left (Iso.refl _), by
    change Mono (𝟙 X.right)
    infer_instance⟩, f ≫ e.hom, e.inv ≫ l, ?_⟩
  apply P.isPushout.of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _)
  all_goals simp [P]

private theorem arrowAdditivity :
    K0.mapOfWaldhausenExact (𝟭 (Arrow Vect)) Functor.IsWaldhausenExact.id =
      K0.mapOfWaldhausenExact targetOnly targetOnly_exact +
        K0.mapOfWaldhausenExact sourceOnly sourceOnly_exact :=
  K0.mapOfWaldhausenExact_additivity targetOnly_exact Functor.IsWaldhausenExact.id
    sourceOnly_exact intoArrow outOfArrow pointwiseCofiber

private abbrev line : Vect := FGModuleCat.of ℚ ℚ

private def identityArrow : Arrow Vect := Arrow.mk (𝟙 line)

private theorem zero_of_section {X : Arrow Vect} (s : sourceOnly.obj X ⟶ X)
    (hs : s ≫ outOfArrow.app X = 𝟙 _) : X.hom = 0 := by
  have hl : s.left = 𝟙 X.left := by
    have h := congrArg (fun k => k.left) hs
    change s.left ≫ 𝟙 X.left = 𝟙 X.left at h
    simpa only [Category.comp_id] using h
  simpa [sourceOnly, hl] using s.w

private theorem nonsplit :
    ¬ ∃ s : sourceOnly.obj identityArrow ⟶ identityArrow,
      s ≫ outOfArrow.app identityArrow = 𝟙 _ := by
  rintro ⟨s, hs⟩
  have hz : (𝟙 line : line ⟶ line) = 0 := zero_of_section s hs
  have he := congrArg (fun g : line ⟶ line => g (1 : ℚ)) hz
  change (1 : ℚ) = 0 at he
  exact one_ne_zero he

private theorem leftFunc_exact : (Arrow.leftFunc : Arrow Vect ⥤ Vect).IsWaldhausenExact where
  map_isZero := left_zero
  map_cofibration _ hf := hf.1
  map_weakEquivalence _ hf := hf.1
  map_pushout _ _ _ _ _ hp := (Arrow.leftFunc : Arrow Vect ⥤ Vect).map_isPushout hp

private theorem rightFunc_exact : (Arrow.rightFunc : Arrow Vect ⥤ Vect).IsWaldhausenExact where
  map_isZero := right_zero
  map_cofibration _ hf := hf.2
  map_weakEquivalence _ hf := hf.2
  map_pushout _ _ _ _ _ hp := (Arrow.rightFunc : Arrow Vect ⥤ Vect).map_isPushout hp

private def endpointDimensions (x : K0 (Arrow Vect)) : ℤ × ℤ :=
  (dimensionLift (K0.mapOfWaldhausenExact _ leftFunc_exact x),
   dimensionLift (K0.mapOfWaldhausenExact _ rightFunc_exact x))

private theorem endpointValues :
    endpointDimensions (K0.mapOfWaldhausenExact targetOnly targetOnly_exact (K0.mk identityArrow)) =
      (0, 1) ∧
    endpointDimensions (K0.mapOfWaldhausenExact (𝟭 (Arrow Vect))
      Functor.IsWaldhausenExact.id (K0.mk identityArrow)) = (1, 1) ∧
    endpointDimensions (K0.mapOfWaldhausenExact sourceOnly sourceOnly_exact (K0.mk identityArrow)) =
      (1, 0) := by
  have hline : dimensionLift (K0.mk line) = 1 := by
    rw [dimensionLift, K0.lift_mk]
    change (Module.finrank ℚ ℚ : ℤ) = 1
    simp
  simp only [endpointDimensions, K0.mapOfWaldhausenExact_mk]
  change (dimensionLift (K0.mk (0 : Vect)), dimensionLift (K0.mk line)) = (0, 1) ∧
    (dimensionLift (K0.mk line), dimensionLift (K0.mk line)) = (1, 1) ∧
    (dimensionLift (K0.mk line), dimensionLift (K0.mk (0 : Vect))) = (1, 0)
  simp [hline]

end

end MathlibExtTest.WaldhausenK0
