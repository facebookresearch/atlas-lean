/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Group.ULift
import MathlibExt.KTheory.Waldhausen.K0.ZeroEndpoints

/-! # Zero endpoints in the Waldhausen K₀ of abelian groups

The trivial group on `ULift PUnit` supplies a zero object other than the chosen one.
The zero map from it to `ℤ` has cofiber map `𝟙 ℤ`, while the isomorphism from
`ULift ℤ` to `ℤ` has cofiber map `ℤ ⟶ ULift PUnit` given by zero.
The tests use these literal pushout squares.
-/

open CategoryTheory Limits ZeroObject WaldhausenKTheory

namespace MathlibExtTest.WaldhausenK0

private local instance : WaldhausenCategoryWithoutGluing AddCommGrpCat where
  cofibrations := MorphismProperty.monomorphisms _
  weakEquivalences := MorphismProperty.isomorphisms _
  cofibrations_isMultiplicative := inferInstance
  cofibrations_respectsIso := inferInstance
  weakEquivalences_isMultiplicative := inferInstance
  weakEquivalences_respectsIso := inferInstance
  zero_isCofibration _ f := mono_of_source_iso_zero f (Iso.refl _)
  cofibration_pushout i hi _ f := by
    have : Mono i := hi
    exact ⟨pushout f i, pushout.inl f i, pushout.inr f i, IsPushout.of_hasPushout f i,
      Abelian.mono_pushout_of_mono_g f i⟩

private abbrev trivialGroup : AddCommGrpCat := AddCommGrpCat.of (ULift.{0} PUnit)

private abbrev integers : AddCommGrpCat := AddCommGrpCat.of ℤ

private abbrev liftedIntegers : AddCommGrpCat := AddCommGrpCat.of (ULift.{0} ℤ)

private def integersIso : liftedIntegers ≅ integers :=
  AddEquiv.toAddCommGrpIso AddEquiv.ulift

private lemma trivialGroup_isZero : IsZero trivialGroup :=
  AddCommGrpCat.isZero_of_subsingleton _

example : (K0.mk trivialGroup : K0 AddCommGrpCat) = 0 := by
  fail_if_success have : trivialGroup = (0 : AddCommGrpCat) := rfl
  exact K0.mk_eq_zero_of_isZero trivialGroup_isZero

example : ¬ IsZero integers := by
  intro h
  have h01 := (AddCommGrpCat.isZero_iff_subsingleton.mp h).elim (0 : ℤ) 1
  exact zero_ne_one h01

private lemma zeroSource : IsCofibrationSequence (0 : trivialGroup ⟶ integers) (𝟙 integers) := by
  refine ⟨?_, trivialGroup_isZero.isoZero.hom, 0, IsPushout.of_horiz_isIso ⟨by simp⟩⟩
  exact mono_of_source_iso_zero _ trivialGroup_isZero.isoZero

private lemma zeroCofiber :
    IsCofibrationSequence integersIso.hom (0 : integers ⟶ trivialGroup) := by
  refine ⟨?_, 0, trivialGroup_isZero.isoZero.inv, IsPushout.of_vert_isIso ⟨by simp⟩⟩
  change Mono integersIso.hom
  infer_instance

example : (K0.mk integers : K0 AddCommGrpCat) = K0.mk integers :=
  K0.mk_eq_of_cofibrationSequence_of_isZero_left zeroSource trivialGroup_isZero

example : (K0.mk integers : K0 AddCommGrpCat) = K0.mk liftedIntegers :=
  K0.mk_eq_of_cofibrationSequence_of_isZero_right zeroCofiber trivialGroup_isZero

end MathlibExtTest.WaldhausenK0
