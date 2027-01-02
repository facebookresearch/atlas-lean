/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.KTheory.Waldhausen.K0.StructureComparison
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Zero

/-! # Enlarging the cofibrations of abelian groups

The mono/iso structure used in `Waldhausen/K0/BasicTests.lean` is the source of the
comparison. Allowing all maps as cofibrations adds the actual cofiber sequence
`ℤ ⟶ 0 ⟶ 0`, with no change to the weak equivalences.
-/

open CategoryTheory Limits ZeroObject WaldhausenKTheory

namespace StructureComparisonTest

noncomputable section

@[instance_reducible]
private def monoIso : WaldhausenCategoryWithoutGluing AddCommGrpCat where
  cofibrations := MorphismProperty.monomorphisms _
  weakEquivalences := MorphismProperty.isomorphisms _
  cofibrations_isMultiplicative := inferInstance
  cofibrations_respectsIso := inferInstance
  weakEquivalences_isMultiplicative := inferInstance
  weakEquivalences_respectsIso := inferInstance
  zero_isCofibration _ f := mono_of_source_iso_zero f (Iso.refl (0 : AddCommGrpCat))
  cofibration_pushout i hi _ f := by
    have : Mono i := hi
    exact ⟨pushout f i, pushout.inl f i, pushout.inr f i, IsPushout.of_hasPushout f i,
      Abelian.mono_pushout_of_mono_g f i⟩

@[instance_reducible]
private def allCof : WaldhausenCategoryWithoutGluing AddCommGrpCat where
  __ := monoIso
  cofibrations := ⊤
  cofibrations_isMultiplicative := inferInstance
  cofibrations_respectsIso := inferInstance
  zero_isCofibration _ _ := trivial
  cofibration_pushout i _ _ f := by
    exact ⟨pushout f i, pushout.inl f i, pushout.inr f i, IsPushout.of_hasPushout f i, trivial⟩

private lemma incl : monoIso.cofibrations ≤ allCof.cofibrations := le_top

local notation "Gmono" => @K0 AddCommGrpCat _ _ monoIso
local notation "Gall" => @K0 AddCommGrpCat _ _ allCof

private def compare : Gmono →+ Gall :=
  K0.compareStructures (W := monoIso) (V := allCof) incl le_rfl

example : Function.Surjective compare :=
  K0.compareStructures_surjective (W := monoIso) (V := allCof) incl le_rfl

private abbrev Z : AddCommGrpCat := AddCommGrpCat.of ℤ
private abbrev Z0 : AddCommGrpCat := 0
private def quit : Z ⟶ Z0 := 0

private lemma quit_isNew : ¬ monoIso.cofibrations quit := by
  intro h
  have : Mono quit := h
  have heq : (𝟙 Z : Z ⟶ Z) = 0 := (cancel_mono quit).mp (by simp [quit])
  have h1 := congrArg (fun m : Z ⟶ Z => m (1 : ℤ)) heq
  simp at h1

private lemma actualSequence : @IsCofibrationSequence AddCommGrpCat _ _ allCof
    Z Z0 Z0 quit (𝟙 Z0) := by
  refine ⟨trivial, quit, 𝟙 Z0, ?_⟩
  apply IsPushout.mk'
  · rfl
  · intro T a b _ _
    exact (isZero_zero AddCommGrpCat).eq_of_src a b
  · intro T a b _
    exact ⟨a, (isZero_zero AddCommGrpCat).eq_of_src _ a,
      (isZero_zero AddCommGrpCat).eq_of_src _ b⟩

/-- The comparison kills the class of the actual source of a newly allowed cofibration.
The source structure did not admit that cofibration. -/
example : ¬ monoIso.cofibrations quit ∧ (@K0.mk AddCommGrpCat _ _ monoIso Z) ∈ compare.ker := by
  refine ⟨quit_isNew, ?_⟩
  change compare (@K0.mk AddCommGrpCat _ _ monoIso Z) = 0
  unfold compare
  rw [K0.compareStructures_mk]
  have h := @K0.mk_eq_of_cofibrationSequence AddCommGrpCat _ _ allCof _ _ _ _ _ actualSequence
  rw [@K0.mk_zero AddCommGrpCat _ _ allCof, add_zero] at h
  exact h.symm

end

end StructureComparisonTest
