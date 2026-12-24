/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ConstructibleComplexesPullback
import MathlibExt.AlgebraicGeometry.ConstructibleComplexesConstructibleConstantSheaf

/-!
# Tests for inverse image of bounded constructible complexes

Check iterated inverse image with arbitrary coefficients and the common stratification
for the inverse image of a rational constant sheaf in a nonzero degree.
-/

noncomputable section

open CategoryTheory
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open WantedExt.AlgebraicGeometry.ConstructibleComplexesWanted

attribute [local instance] HasDerivedCategory.standard

example (k : Type) [hk : Field k] (X Y Z : ComplexScheme) [hX : IsComplexVariety X]
    [hY : IsComplexVariety Y] [hZ : IsComplexVariety Z] (f : X ⟶ Y) (g : Y ⟶ Z)
    (K : CoefficientDerived k (space Z)) (hK : ConstructibleComplexes.boundedConstructible k Z K) :
    ConstructibleComplexes.boundedConstructible k X
      ((derivedPullback k (spaceMap f)).obj ((derivedPullback k (spaceMap g)).obj K)) :=
  constructible_pullback k X Y f _ (constructible_pullback k Y Z g K hK)

example (X Y : ComplexScheme) [hX : IsComplexVariety X] [hY : IsComplexVariety Y] (f : X ⟶ Y) :
    let K := DerivedCategory.Plus.ι.obj
      ((DerivedCategory.Plus.singleFunctor (RationalSheaf (space Y)) (-2)).obj
        (rationalConstantSheaf (space Y)))
    ∃ R : AlgebraicStratification X, ∀ b j,
      PerverseSheaves.IsFiniteRankLocalSystem (space (R.stratum b))
        ((ConstructibleComplexes.pullback ℚ (spaceMap (R.inclusion b))).obj
          ((DerivedCategory.homologyFunctor _ j).obj ((derivedPullback ℚ (spaceMap f)).obj K))) :=
  (constructible_pullback ℚ X Y f _ (constructible_constantSheaf ℚ Y (-2))).2
