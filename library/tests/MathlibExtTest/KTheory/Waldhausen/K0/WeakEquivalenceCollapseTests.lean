/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Algebra.Category.Grp.Zero
import MathlibExt.KTheory.Waldhausen.K0.WeakEquivalenceCollapse

/-! # Group-wide Waldhausen `K₀` vanishing for epi weak equivalences -/

open CategoryTheory Limits ZeroObject WaldhausenKTheory

namespace MathlibExtTest.WaldhausenK0

/- The private mono/epi fixture is adapted from this project's
`MathlibExtTest/KTheory/Waldhausen/K0/BasicTests.lean` (Apache-2.0). -/
private local instance epiWaldhausen : WaldhausenCategoryWithoutGluing AddCommGrpCat where
  cofibrations := MorphismProperty.monomorphisms _
  weakEquivalences := MorphismProperty.epimorphisms _
  cofibrations_isMultiplicative := inferInstance
  cofibrations_respectsIso := inferInstance
  weakEquivalences_isMultiplicative := inferInstance
  weakEquivalences_respectsIso := inferInstance
  zero_isCofibration _ f := mono_of_source_iso_zero f (Iso.refl (0 : AddCommGrpCat))
  cofibration_pushout i hi _ f := by
    have : Mono i := hi
    exact ⟨pushout f i, pushout.inl f i, pushout.inr f i, IsPushout.of_hasPushout f i,
      Abelian.mono_pushout_of_mono_g f i⟩

example (a : K0 AddCommGrpCat) : a = 0 := by
  apply K0.eq_zero_of_weakEquivalence_zigzags (isZero_zero AddCommGrpCat) _ a
  intro X
  let Y := X ⊞ AddCommGrpCat.of ℤ
  let p : Y ⟶ X := biprod.fst
  let q : Y ⟶ (0 : AddCommGrpCat) := 0
  have hp : Epi p := by dsimp [p, Y]; infer_instance
  have hq : Epi q := epi_of_target_iso_zero q (Iso.refl _)
  exact .trans _ Y _ (.symm _ _ (.rel _ _ ⟨p, hp⟩)) (.rel _ _ ⟨q, hq⟩)

section MonoClient

private local instance (priority := high) : WaldhausenCategoryWithoutGluing AddCommGrpCat where
  __ := epiWaldhausen
  weakEquivalences := MorphismProperty.monomorphisms _
  weakEquivalences_isMultiplicative := inferInstance
  weakEquivalences_respectsIso := inferInstance

example (a : K0 AddCommGrpCat) : a = 0 := by
  apply K0.eq_zero_of_weakEquivalence_zigzags (isZero_zero AddCommGrpCat) _ a
  intro X
  let f : (0 : AddCommGrpCat) ⟶ X := 0
  have hf : Mono f := mono_of_source_iso_zero f (Iso.refl _)
  exact .symm _ _ (.rel _ _ ⟨f, hf⟩)

-- For ℤ, the reversed step cannot be replaced by a forward weak equivalence to zero.
example (f : AddCommGrpCat.of ℤ ⟶ (0 : AddCommGrpCat)) : ¬ IsWeakEquivalence f := by
  intro hf
  have : Mono f := hf
  have h : (𝟙 (AddCommGrpCat.of ℤ)) = 0 :=
    (cancel_mono f).mp ((isZero_zero AddCommGrpCat).eq_of_tgt _ _)
  have h1 := congrArg (fun g : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ => g (1 : ℤ)) h
  simp at h1

end MonoClient

end MathlibExtTest.WaldhausenK0
