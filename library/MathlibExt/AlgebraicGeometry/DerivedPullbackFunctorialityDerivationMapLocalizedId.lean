/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedGlobalCotangentModels
import MathlibExt.AlgebraicGeometry.GlobalClosedPullbackLocalizedId

/-!
# The identity on global derivation spaces

The map of global derivation spaces for the identity of a split square-zero family becomes
the identity in the localization at weak equivalences.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WantedExt.AlgebraicGeometry.DerivedPullbackFunctorialityWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.DerivedFamilyDerivations
open MathlibExt.AlgebraicGeometry.DerivedSquareZeroFamilies
open MathlibExt.AlgebraicGeometry.DerivedGlobalCotangentModels

universe u

variable {k : Type u} [CommRing k] {X : Prestack k} {B : DerivationBase X}

private theorem identityDiagram {E : SquareZeroFamily X}
    (h : liftMap (squareZeroFamilyId E) ≫ liftProjection X E = liftProjection X E) :
    derivationDiagramMap (B := B) (squareZeroFamilyId E) h = 𝟙 _ := by
  have hi : liftMap (squareZeroFamilyId E) = 𝟙 _ := by
    change (mappingFamiliesFunctor X).map (Functor.whiskerRight (𝟙 E.algebra) X) = _
    rw [Functor.whiskerRight_id', (mappingFamiliesFunctor X).map_id]
    rfl
  unfold derivationDiagramMap derivationDiagram
  apply pullback.hom_ext <;> simp [hi]

/-- After inverting weak equivalences, the identity induces the identity of derivation spaces. -/
public theorem derivationMap_localized_id {E : SquareZeroFamily X} (DE : DerivationModel B E)
    (h : liftMap (squareZeroFamilyId E) ≫ liftProjection X E = liftProjection X E) :
    (spaceQ.{u}).map (derivationMap (squareZeroFamilyId E) h DE DE) = 𝟙 _ := by
  apply localized_limit_id DE.replacement.diagram DE.replacement.map
    (fun j => ⟨DE.replacement.mono j, DE.replacement.weak j⟩) DE.replacement.fibrant
    (derivationMapLift (squareZeroFamilyId E) h DE DE)
  have hℓ := derivationMapLift_spec (squareZeroFamilyId E) h DE DE
  unfold IsDerivationLift at hℓ
  rwa [identityDiagram, Category.id_comp] at hℓ

end WantedExt.AlgebraicGeometry.DerivedPullbackFunctorialityWanted
