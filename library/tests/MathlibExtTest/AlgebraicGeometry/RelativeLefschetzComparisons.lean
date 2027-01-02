/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RelativeLefschetzComparisons

/-!
# Tests for the hyperplane comparisons

Check the normalization in degree zero, the target of the first power with `d = 1`,
and the effect of a zero class on the direct-image map.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open ComplexAnalytification PerverseSheaves RelativeLefschetz
open WantedExt.AlgebraicGeometry.RelativeLefschetzWanted

attribute [local instance] HasDerivedCategory.standard

variable {X Y : ComplexScheme} {f : X ⟶ Y} {n : ℕ} (E : RelativeProjectiveEmbedding f n)

/-- In degree zero the inverse image comparison agrees with the Betti unit comparison. -/
example : (hyperplaneComparisons E 0 1).pullbackSource =
    BettiFunctoriality.unitInverseImageIso (spaceMap E.classifyingMap) := rfl

/-- The first power starting in degree `-1` ends at the shift by three. -/
example : (hyperplaneComparisons E 1 1).projectiveTarget =
    ((DerivedCategory.singleFunctors
      (RationalSheaf (space (ProjectiveSpace.projectiveSpace ℂ n)))).shiftIso
        3 (-3) 0 (by decide)).symm.app
        (rationalConstantSheaf (space (ProjectiveSpace.projectiveSpace ℂ n))) := rfl

/-- For the zeroth power the direct image comparison is the canonical zero shift. -/
example (d : ℕ) : (hyperplaneComparisons E d 0).directImageTarget.hom =
    (shiftFunctorZero (RationalDerived (space Y)) ℤ).inv.app
      (ConstructibleComplexes.normalizedDirectImage ℚ X Y f d) := by
  let pushforwardCommShift : (ConstructibleComplexes.derivedPushforwardPlus ℚ f).CommShift ℤ := by
    unfold ConstructibleComplexes.derivedPushforwardPlus
    infer_instance
  exact ((DerivedCategory.Plus.singleFunctors (RationalSheaf (space X))).postcomp
    (ConstructibleComplexes.derivedPushforwardPlus ℚ f)).shiftIso_zero_inv_app
      (-(d : ℤ)) (rationalConstantSheaf (space X))

/-- The first power of the zero class vanishes after pullback and direct image. -/
example (d : ℕ) : hyperplaneImageMap E d 1 0 (hyperplaneComparisons E d 1) = 0 := by
  have h : DerivedCategory.Plus.ι.preimage
      (hyperplanePullbackMap E d 1 0 (hyperplaneComparisons E d 1)) = 0 := by
    apply DerivedCategory.Plus.ι.map_injective
    rw [Functor.map_preimage, Functor.map_zero]
    simp [hyperplanePullbackMap, degreeTwoPower]
  have pushforwardZero :
      (ConstructibleComplexes.derivedPushforwardPlus ℚ f).PreservesZeroMorphisms := by
    unfold ConstructibleComplexes.derivedPushforwardPlus
    infer_instance
  unfold hyperplaneImageMap
  erw [h, Functor.map_zero, Limits.zero_comp]
