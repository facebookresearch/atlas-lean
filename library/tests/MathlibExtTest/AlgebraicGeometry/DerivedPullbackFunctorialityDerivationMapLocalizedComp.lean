/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedPullbackFunctorialityDerivationMapLocalizedComp

/-!
# Tests for composites of maps of global derivation spaces

The projection equation holds for every map of split square-zero families. After localization the
composite of two maps of derivation spaces does not depend on the model of the middle family, the
composition law extends to three maps, and the identity induces an idempotent.
-/

namespace MathlibExtTest.AlgebraicGeometry.DerivedPullbackFunctorialityDerivationMapLocalizedComp

open CategoryTheory
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.DerivedFamilyDerivations
open MathlibExt.AlgebraicGeometry.DerivedSquareZeroFamilies
open MathlibExt.AlgebraicGeometry.DerivedGlobalCotangentModels
open WantedExt.AlgebraicGeometry.DerivedPullbackFunctorialityWanted

universe u

variable {k : Type u} [CommRing k] {X : Prestack k} {B : DerivationBase X}
  {E F G H : SquareZeroFamily X}

private theorem projection (f : SquareZeroFamilyMap E F) :
    liftMap f ≫ liftProjection X F = liftProjection X E := by
  change (mappingFamiliesFunctor X).map _ ≫ (mappingFamiliesFunctor X).map _ =
    (mappingFamiliesFunctor X).map _
  rw [← Functor.map_comp, ← Functor.whiskerRight_comp, f.projection]

example (f : SquareZeroFamilyMap E F) (g : SquareZeroFamilyMap F G) (DE : DerivationModel B E)
    (DF DF' : DerivationModel B F) (DG : DerivationModel B G) :
    spaceQ.map (derivationMap f (projection f) DE DF ≫ derivationMap g (projection g) DF DG) =
      spaceQ.map (derivationMap f (projection f) DE DF' ≫
        derivationMap g (projection g) DF' DG) := by
  rw [Functor.map_comp, Functor.map_comp,
    ← derivationMap_localized_comp f g _ _ (projection _) DE DF DG,
    ← derivationMap_localized_comp f g _ _ (projection _) DE DF' DG]

example (f : SquareZeroFamilyMap E F) (g : SquareZeroFamilyMap F G) (h : SquareZeroFamilyMap G H)
    (DE : DerivationModel B E) (DF : DerivationModel B F) (DG : DerivationModel B G)
    (DH : DerivationModel B H) :
    spaceQ.map (derivationMap (squareZeroFamilyComp (squareZeroFamilyComp f g) h)
        (projection _) DE DH) =
      spaceQ.map (derivationMap f (projection f) DE DF) ≫
        spaceQ.map (derivationMap g (projection g) DF DG) ≫
          spaceQ.map (derivationMap h (projection h) DG DH) := by
  rw [derivationMap_localized_comp _ h (projection _) (projection h) _ DE DG DH,
    derivationMap_localized_comp f g (projection f) (projection g) _ DE DF DG, Category.assoc]

example (DE : DerivationModel B E) :
    spaceQ.map (derivationMap (squareZeroFamilyId E) (projection _) DE DE) ≫
        spaceQ.map (derivationMap (squareZeroFamilyId E) (projection _) DE DE) =
      spaceQ.map (derivationMap (squareZeroFamilyId E) (projection _) DE DE) := by
  have h : squareZeroFamilyComp (squareZeroFamilyId E) (squareZeroFamilyId E) =
      squareZeroFamilyId E := squareZeroFamilyMap_ext (Category.id_comp _)
  have hc := derivationMap_localized_comp (squareZeroFamilyId E) (squareZeroFamilyId E)
    (projection _) (projection _) (projection _) DE DE DE
  simp only [h] at hc
  exact hc.symm

end MathlibExtTest.AlgebraicGeometry.DerivedPullbackFunctorialityDerivationMapLocalizedComp
