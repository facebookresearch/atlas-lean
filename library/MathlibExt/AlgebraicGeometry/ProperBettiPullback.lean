/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.BettiCompactSectionSupport
public import MathlibExt.AlgebraicGeometry.ProperComplexPointCompactness
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived

/-!
# Proper pullback of compactly supported Betti cohomology

Exactness of inverse image gives the coefficient comparison. The section map
and the two derived units give a map on cochain complexes, which descends by
the universal property of the right derived functor of compact sections.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Functor
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.ProperBettiFunctoriality

attribute [local instance] HasDerivedCategory.standard

namespace MathlibExt.AlgebraicGeometry.ProperBettiFunctoriality

open CompactSupportBetti ConstructibleComplexes BettiFunctoriality

variable {Z W : TopCat.{0}} (f : Z ⟶ W)

private lemma isIso_pullback_unit : IsIso (pullback ℚ f).rightDerivedFunctorPlusUnit := by
  have h : (CochainComplex.Plus.quasiIso (RationalSheaf W)).IsInvertedBy
      ((pullback ℚ f).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) := by
    intro K L φ hφ
    rw [CochainComplex.Plus.quasiIso_iff] at hφ
    refine Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso _) _ ?_
    rw [CochainComplex.Plus.quasiIso_iff]
    exact HomologicalComplex.quasiIso_map_of_preservesHomology φ.hom (pullback ℚ f)
  exact Functor.isIso_of_isRightDerivedFunctor_of_inverts _
    (pullback ℚ f).rightDerivedFunctorPlusUnit h

private lemma isIso_unit_comparison
    (k : unitComplex Z ⟶ (pullback ℚ f).mapCochainComplexPlus.obj (unitComplex W))
    (h : IsIso k.hom) : IsIso (DerivedCategory.Plus.Q.map k ≫
      (pullback ℚ f).rightDerivedFunctorPlusUnit.app (unitComplex W)) := by
  have := isIso_pullback_unit f
  have : IsIso k := (ObjectProperty.isIso_hom_iff k).mp h
  infer_instance

private lemma isIso_coefficientUnitMap : IsIso (coefficientUnitMap f) := by
  unfold coefficientUnitMap
  apply isIso_unit_comparison
  exact (((CochainComplex.singleFunctor (RationalSheaf Z) 0).mapIso
    ((constantPullbackIso f).app (ModuleCat.of ℚ ℚ)).symm) ≪≫
    ((HomologicalComplex.singleMapHomologicalComplex (pullback ℚ f)
      (ComplexShape.up ℤ) 0).app (rationalConstantSheaf W)).symm).isIso_hom

private def cochainPullback (P : SectionSupport f) :
    (sections W).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶
      DerivedCategory.Plus.Q ⋙ inverseImagePlus f ⋙ compactDerived Z :=
  whiskerRight (sectionPullbackNat f P).mapCochainComplexPlus DerivedCategory.Plus.Q ≫
    whiskerLeft (pullback ℚ f).mapCochainComplexPlus (sections Z).rightDerivedFunctorPlusUnit ≫
    whiskerRight (pullback ℚ f).rightDerivedFunctorPlusUnit (compactDerived Z)

/-- The ordinary pullback of compact sections extends to the normalized derived
pullback whenever the adjunction unit preserves compact support. -/
def ProperPullback.ofSectionSupport (P : SectionSupport f) : ProperPullback f := by
  have := isIso_coefficientUnitMap f
  exact {
    support := P
    unitIso := (asIso (coefficientUnitMap f)).symm
    unit_normalization := rfl
    map := (compactDerived W).rightDerivedDesc (sections W).rightDerivedFunctorPlusUnit
      (CochainComplex.Plus.quasiIso _) _ (cochainPullback f P)
    compatibility := fun K ↦ (compactDerived W).rightDerived_fac_app
      (sections W).rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso _) _
      (cochainPullback f P) K }

end MathlibExt.AlgebraicGeometry.ProperBettiFunctoriality

namespace WantedExt.AlgebraicGeometry.GeometricVerdierDualityWanted

open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ComplexAnalytification

-- The variety hypotheses retain the stated domain. The construction itself
-- works for any universally closed morphism of schemes over the complex numbers.
/-- A proper algebraic map supplies the support-preserving inverse-image
section map and its enhancement fixed by the actual right-derived units. -/
public def properPullback (X Y : ComplexScheme)
    [_hX : IsComplexVariety X] [_hY : IsComplexVariety Y] (f : X ⟶ Y) [IsProper f.left] :
    ProperPullback (spaceMap f) :=
  ProperPullback.ofSectionSupport _
    (SectionSupport.of_isCompact_preimage _ (isProperMap_spaceMap f).isCompact_preimage)

end WantedExt.AlgebraicGeometry.GeometricVerdierDualityWanted
