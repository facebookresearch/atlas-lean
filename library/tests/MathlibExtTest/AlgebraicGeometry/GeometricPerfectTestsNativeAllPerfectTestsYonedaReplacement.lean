/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.GeometricPerfectTestsNativeAllPerfectTestsYonedaReplacement

/-! # Testing the native augmented Yoneda diagram at perfect tests and on homogeneous arrows -/

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.GeometricPerfectDGYonedaModels
open WantedExt.AlgebraicGeometry.GeometricPerfectTestsWanted

universe u

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
    (L : EtalePullbackSystem O) (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
    (R : ChartRestrictionSystem O) (D : ProperSpaceSituation.{u}) (T : AffineProperFamily D)
    (S : ScalarLinearitySource T.ring (affineProperProjection D T))
    (U : RestrictionModel (perfectIntoQCoh O L J R S))
    (Q : CofibrantReplacement (qcohDGCategory O L J R S))

local notation "P" => native_all_perfect_tests_yoneda_replacement O L J R D T S U Q
local notation "F" => augmentedRestrictedYoneda O L J R S U Q
local notation "k" => LargeScalar T.ring
local notation "raw" => cofibrantModulesToRaw (perfectDGCategory O L J R S)
local notation "point" => yonedaModuleReplacement O L J R S U Q P

-- A negative-degree coefficient on any perfect test has an exact preimage under the augmentation.
example (x : Q.category) (t : perfectDGCategory O L J R S)
    (z : (((F).obj x).toEnrichedFunctor.obj (op t)).X (-3)) :
    ∃ a : (((P).functor.obj x).obj.toEnrichedFunctor.obj (op t)).X (-3),
      (moduleComponent (point x).augmentation (op t)).f (-3) a = z :=
  ((point x).trivialFibration (op t)).2 (-3) z

-- The very same coefficient map induces a quasi-isomorphism, not merely a degreewise surjection.
example (x : Q.category) (t : perfectDGCategory O L J R S) :
    QuasiIso (moduleComponent (point x).augmentation (op t)) :=
  ((point x).trivialFibration (op t)).1

-- A nonzero-degree source arrow commutes with the actual augmentation of the whole diagram.
example {x y : Q.category} (a : DGHom k 2 x y) :
    dgComp k (((P).functor.comp (Cochains k) raw).dgMap 2 a)
        ((P).augmentation.dgApp y) (add_zero 2) =
      dgComp k ((P).augmentation.dgApp x) ((F).dgMap 2 a) (zero_add 2) :=
  (P).augmentation.dgComp_dgMap_dgApp a
