/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.ProperBettiPullback

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.CompactSupportBetti
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open MathlibExt.AlgebraicGeometry.ProperBettiFunctoriality
open WantedExt.AlgebraicGeometry.GeometricVerdierDualityWanted

attribute [local instance] HasDerivedCategory.standard

variable (X Y : ComplexScheme) [IsComplexVariety X] [IsComplexVariety Y]
  (f : X ⟶ Y) [IsProper f.left]

example : (properPullback X Y f).unitIso.inv = coefficientUnitMap (spaceMap f) :=
  (properPullback X Y f).unit_normalization

-- The comparison uses the adjunction-unit section map on every complex.
example (K : CochainComplex.Plus (RationalSheaf (space Y))) :
    (sections (space Y)).rightDerivedFunctorPlusUnit.app K ≫
      (properPullback X Y f).map.app (DerivedCategory.Plus.Q.obj K) =
    DerivedCategory.Plus.Q.map
      ((sectionPullbackNat (spaceMap f) (properPullback X Y f).support).mapCochainComplexPlus.app K) ≫
      (sections (space X)).rightDerivedFunctorPlusUnit.app
        ((pullback ℚ (spaceMap f)).mapCochainComplexPlus.obj K) ≫
      (compactDerived (space X)).map ((pullback ℚ (spaceMap f)).rightDerivedFunctorPlusUnit.app K) :=
  (properPullback X Y f).compatibility K
