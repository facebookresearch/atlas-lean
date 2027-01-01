/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedPullbackFunctorialityDerivationMapOfLocalized

/-!
# Tests for the independence of the lift for maps of global derivation spaces

After localization any lift can replace the chosen one, a lift can be changed by a map that fixes
the augmentation, and all lifts agree on the zero derivation.
-/

namespace MathlibExtTest.AlgebraicGeometry.DerivedPullbackFunctorialityDerivationMapOfLocalized

open CategoryTheory
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.DerivedFamilyDerivations
open MathlibExt.AlgebraicGeometry.DerivedSquareZeroFamilies
open MathlibExt.AlgebraicGeometry.DerivedGlobalCotangentModels
open WantedExt.AlgebraicGeometry.DerivedPullbackFunctorialityWanted

universe u

variable {k : Type u} [CommRing k] {X : Prestack k} {B : DerivationBase X}
  {E F : SquareZeroFamily X} (f : SquareZeroFamilyMap E F)
  (h : liftMap f ≫ liftProjection X F = liftProjection X E)
  (DE : DerivationModel B E) (DF : DerivationModel B F)
  {ℓ ℓ' : DE.replacement.diagram ⟶ DF.replacement.diagram}

example (hℓ : IsDerivationLift f h DE DF ℓ) :
    spaceQ.map (derivationMapOf ℓ) = spaceQ.map (derivationMap f h DE DF) :=
  derivationMapOf_localized f h DE DF hℓ (derivationMapLift_spec f h DE DF)

example (a : DE.replacement.diagram ⟶ DE.replacement.diagram)
    (ha : DE.replacement.map ≫ a = DE.replacement.map) (hℓ : IsDerivationLift f h DE DF ℓ) :
    spaceQ.map (derivationMapOf (a ≫ ℓ)) = spaceQ.map (derivationMapOf ℓ) := by
  refine derivationMapOf_localized f h DE DF ?_ hℓ
  unfold IsDerivationLift
  rw [← Category.assoc, ha]
  exact hℓ

example (hℓ : IsDerivationLift f h DE DF ℓ) (hℓ' : IsDerivationLift f h DE DF ℓ') :
    spaceQ.map (origin DE ≫ derivationMapOf ℓ) = spaceQ.map (origin DE ≫ derivationMapOf ℓ') := by
  rw [Functor.map_comp, Functor.map_comp, derivationMapOf_localized f h DE DF hℓ hℓ']

end MathlibExtTest.AlgebraicGeometry.DerivedPullbackFunctorialityDerivationMapOfLocalized
