/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FixedBundleSource

/-! # Tests for the weight-zero source bundles -/

open CategoryTheory CategoryTheory.MonObj AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open AlgebraicBundleGeometry IntegralChowChernModels AlgebraicWeightBundleModels
open TorusFixedSchemeModels DerivedTwoTermObstructionModels FixedDerivedObstructionMaps
open EquivariantPerfectObstructionTheoryModels EquivariantVirtualClassModels
open WantedExt.AlgebraicGeometry.VirtualLocalizationSources

variable (X : Over base) [ModObj Gm X] (E : EquivariantPOT X) (F : SchemeData)
  (i : F.scheme ⟶ X) (hi : FixedPoint Gm X i) (W : FixedTerms E.terms i hi)

-- No trivial character in the negative term gives the rank-zero bundle.
example (h : ∀ j, ¬ IsTrivialCharacter (W.negative.character j)) :
    IsBundle W.negative.fixed 0 := by
  simpa [fixedRank, h] using (actual_fixed_bundle_source X E F i hi W).negative

-- When all characters are trivial, the whole degree-zero rank survives.
example (h : ∀ j, IsTrivialCharacter (W.degreeZero.character j)) :
    IsBundle W.degreeZero.fixed (∑ j, W.degreeZero.rank j) := by
  simpa [fixedRank, h] using (actual_fixed_bundle_source X E F i hi W).degreeZero

-- The model still restricts the original differential by inclusion and projection.
example :
    (fixedModel E.terms i hi W (actual_fixed_bundle_source X E F i hi W)).differential =
      W.negative.fixedInclusion ≫ (Scheme.Modules.pullback i.left).map
        E.terms.obstruction.model.differential ≫ W.degreeZero.fixedProjection := rfl
