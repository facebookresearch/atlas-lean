/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedPullbackFunctorialityDerivationMapLocalizedId

/-!
# Tests for the identity on global derivation spaces

The identity family map satisfies the projection equation. Its chosen lift acts trivially
on the global space after localization, in particular on the distinguished zero derivation.
-/

namespace MathlibExtTest.AlgebraicGeometry.DerivedPullbackFunctorialityDerivationMapLocalizedId

open CategoryTheory
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.DerivedFamilyDerivations
open MathlibExt.AlgebraicGeometry.DerivedSquareZeroFamilies
open MathlibExt.AlgebraicGeometry.DerivedGlobalCotangentModels
open WantedExt.AlgebraicGeometry.DerivedPullbackFunctorialityWanted

universe u

variable {k : Type u} [CommRing k] {X : Prestack k} {B : DerivationBase X}
  {E : SquareZeroFamily X} (DE : DerivationModel B E)

private theorem id_projection (E : SquareZeroFamily X) :
    liftMap (squareZeroFamilyId E) ≫ liftProjection X E = liftProjection X E := by
  change (mappingFamiliesFunctor X).map (Functor.whiskerRight (𝟙 E.algebra) X) ≫ _ = _
  rw [Functor.whiskerRight_id', (mappingFamiliesFunctor X).map_id]
  exact Category.id_comp (liftProjection X E)

example : spaceQ.map (derivationMap (squareZeroFamilyId E) (id_projection E) DE DE) = 𝟙 _ :=
  derivationMap_localized_id DE _

example : spaceQ.map (origin DE ≫
    derivationMapOf (derivationMapLift (squareZeroFamilyId E) (id_projection E) DE DE)) =
    spaceQ.map (origin DE) := by
  rw [← derivationMap_eq_derivationMapOf, Functor.map_comp, derivationMap_localized_id,
    Category.comp_id]

end MathlibExtTest.AlgebraicGeometry.DerivedPullbackFunctorialityDerivationMapLocalizedId
