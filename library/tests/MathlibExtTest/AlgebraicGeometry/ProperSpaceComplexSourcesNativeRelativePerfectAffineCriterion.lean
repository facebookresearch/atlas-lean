/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ProperSpaceComplexSourcesNativeRelativePerfectAffineCriterion

/-!
# Tests for the native relative perfect affine criterion

The test complex has a free rank-two integral module in degree two.
The tests cover both directions and both sides of the tensor-homology bound.
-/

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.ProperComplexFamilySources

noncomputable section

attribute [local instance] HasDerivedCategory.standard

/-- A nonzero finite free complex concentrated in degree two. -/
private def rankTwoComplex : CochainComplex (ModuleCat ℤ) ℤ :=
  (HomologicalComplex.single (ModuleCat ℤ) (.up ℤ) 2).obj
    (ModuleCat.of ℤ (Fin 2 → ℤ))

private lemma rankTwoOutside (n : ℤ) (hn : n ≠ 2) : IsZero (rankTwoComplex.X n) :=
  HomologicalComplex.isZero_single_obj_X _ _ _ _ hn

/-- The identity augmentation is a bounded finite-projective resolution. -/
private def rankTwoResolution :
    PseudoCoherentResolution (CommRingCat.of ℤ) rankTwoComplex where
  complex := rankTwoComplex
  upper := 2
  above n hn := rankTwoOutside n (by omega)
  finite n := by
    by_cases hn : n = 2
    · subst n
      change Module.Finite ℤ (Fin 2 → ℤ)
      infer_instance
    · have := ModuleCat.subsingleton_of_isZero (rankTwoOutside n hn)
      infer_instance
  projective n := by
    by_cases hn : n = 2
    · subst n
      change Module.Projective ℤ (Fin 2 → ℤ)
      infer_instance
    · have := ModuleCat.subsingleton_of_isZero (rankTwoOutside n hn)
      infer_instance
  augmentation := 𝟙 _
  quasiIso := by infer_instance

private lemma rankTwoTensorOutside (M : ModuleCat ℤ) (i : ℤ)
    (hi : i < 2 ∨ 2 < i) :
    IsZero ((HomologicalComplex.homologyFunctor (ModuleCat ℤ) (.up ℤ) i).obj
      (restrictedTensorComplex (𝟙 (CommRingCat.of ℤ)) rankTwoResolution M)) := by
  have hz := rankTwoOutside i (by omega)
  have ht : IsZero
      ((restrictedTensorComplex (𝟙 (CommRingCat.of ℤ)) rankTwoResolution M).X i) :=
    (CategoryTheory.MonoidalCategory.tensorRight M).map_isZero
      ((ModuleCat.restrictScalars (RingHom.id ℤ)).map_isZero hz)
  exact ShortComplex.isZero_homology_of_isZero_X₂ _ ht

private lemma rankTwoCanonical :
    IsCanonicalRelativePerfect (𝟙 (CommRingCat.of ℤ)) (RingHom.Flat.id ℤ)
      rankTwoComplex :=
  ⟨rankTwoResolution, 2, 2, rankTwoTensorOutside⟩

example : rankTwoComplex.X 2 ≅ ModuleCat.of ℤ (Fin 2 → ℤ) :=
  HomologicalComplex.singleObjXSelf _ _ _

example (M : ModuleCat ℤ) (i : ℤ) (hi : i < 2) :
    IsZero ((HomologicalComplex.homologyFunctor (ModuleCat ℤ) (.up ℤ) i).obj
      (restrictedTensorComplex (𝟙 (CommRingCat.of ℤ)) rankTwoResolution M)) :=
  rankTwoTensorOutside M i (Or.inl hi)

example (M : ModuleCat ℤ) (i : ℤ) (hi : 2 < i) :
    IsZero ((HomologicalComplex.homologyFunctor (ModuleCat ℤ) (.up ℤ) i).obj
      (restrictedTensorComplex (𝟙 (CommRingCat.of ℤ)) rankTwoResolution M)) :=
  rankTwoTensorOutside M i (Or.inr hi)

example :
    IsCanonicalRelativePerfect (𝟙 (CommRingCat.of ℤ)) (RingHom.Flat.id ℤ)
      rankTwoComplex := rankTwoCanonical

example : HasRelativePerfectPresentation (𝟙 (CommRingCat.of ℤ)) rankTwoComplex :=
  (native_relative_perfect_affine_criterion _ _ _ (RingHom.Flat.id ℤ) _).mp
    rankTwoCanonical

example (h : HasRelativePerfectPresentation (𝟙 (CommRingCat.of ℤ)) rankTwoComplex) :
    IsCanonicalRelativePerfect (𝟙 (CommRingCat.of ℤ)) (RingHom.Flat.id ℤ)
      rankTwoComplex :=
  (native_relative_perfect_affine_criterion _ _ _ (RingHom.Flat.id ℤ) _).mpr h
