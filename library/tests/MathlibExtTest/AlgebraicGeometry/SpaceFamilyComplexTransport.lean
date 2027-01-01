/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SpaceFamilyComplexTransport

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry AlgebraicSpaceComplexSourceSites ProperSpaceComplexFamilies
open ClassicalComplexesSourceModels SpaceComplexAffinePresentations

universe u

variable (O : ∀ S : Scheme.{u}, EtaleStructureSource S) [SourceTheory.{u}]
  (P : PullbackSystem.{u}) (L : EtalePullbackSystem O)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A) (R : ChartRestrictionSystem O)
  (D : ProperSpaceSituation.{u}) (T T' : FamilyTest D) (h : T ⟶ T')

example (E : Derived (familySpace D T'))
    (hE : SpaceComplexAffinePresentations.ComplexesProperty P L J R D T' E) :
    SpaceComplexAffinePresentations.IsRelativelyPerfect L J R D T ((pull P (familyMap h)).obj E) ∧
      ProperSpaceComplexFamilies.HasNoNegativeFibreExt P D T ((pull P (familyMap h)).obj E) :=
  (native_space_complexes_pullback_preserves O P L J R D T T' h).preserves E hE
