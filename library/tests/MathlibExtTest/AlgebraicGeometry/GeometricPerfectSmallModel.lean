/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.GeometricPerfectSmallModel
import Batteries.Tactic.Lint

open CategoryTheory AlgebraicGeometry
open MathlibExt.DGSource
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open WantedExt.AlgebraicGeometry.GeometricPerfectTestsWanted

universe u

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (L : EtalePullbackSystem O)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (R : ChartRestrictionSystem O)
  (D : ProperSpaceSituation.{u}) (T : AffineProperFamily D)
  (S : ScalarLinearitySource T.ring (affineProperProjection D T))
  (C : CochainLiftModel T.ring)

local notation "M" => native_small_perfect_test_model O L J R D T S C
local notation "𝕜" => LargeScalar T.ring

-- Every test is represented by a small object, up to homotopy, not just after forgetting maps.
example (E : perfectDGCategory O L J R S) :
    ∃ i : (M).category, Nonempty (DGHomotopyCategory.of 𝕜 ((M).realization.obj (ULift.up i)) ≅
      DGHomotopyCategory.of 𝕜 E) := by
  obtain ⟨i, hi⟩ := (M).quasiEquivalence.essentiallySurjective E
  exact ⟨i.down, hi⟩

-- The map is bijective even on homogeneous cochains, in every integer degree.
example (i j : liftedDGCategory C (M).category) (n : ℤ) :
    Function.Bijective ((M).realization.dgMap n (X := i) (Y := j)) := by
  have := native_small_perfect_test_model_isIso O L J R D T S C i j
  have h : ⇑((M).realization.dgMap n (X := i) (Y := j)) =
      ⇑(((M).realization.map i j).f n) := funext fun a => (M).realization.dgMap_apply a
  rw [h]
  exact ConcreteCategory.bijective_of_isIso (((M).realization.map i j).f n)

#print axioms native_small_perfect_test_model
#print axioms native_small_perfect_test_model_isIso
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.GeometricPerfectSmallModel
