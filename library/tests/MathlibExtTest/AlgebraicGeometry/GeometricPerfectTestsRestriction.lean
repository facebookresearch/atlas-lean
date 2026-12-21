/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.GeometricPerfectTestsRestriction
import Batteries.Tactic.Lint

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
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

-- Restricting a representable computes the geometric Hom complex at the original perfect test.
example (E : qcohDGCategory O L J R S) (P : perfectDGCategory O L J R S) :
    (((native_all_perfect_tests_restriction O L J R D T S).functor.obj
      ((dgYoneda (LargeScalar T.ring)).obj E)).toEnrichedFunctor.obj (op P)) =
      dgHomComplex (LargeScalar T.ring) P.obj E.obj :=
  (congrArg (fun M : RightModule (LargeScalar T.ring) (perfectDGCategory O L J R S) ↦
    M.toEnrichedFunctor.obj (op P))
    ((native_all_perfect_tests_restriction O L J R D T S).object_eq _)).trans
      (allPerfectTestsYoneda_value O L J R S E (op P))

-- Restricting a homogeneous Yoneda map evaluates it at the image of the perfect test, in any degree.
example (E F : qcohDGCategory O L J R S) (n : ℤ) (a : DGHom (LargeScalar T.ring) n E F)
    (P : perfectDGCategory O L J R S) :
    HEq (DGFunctor.dgApp (LargeScalar T.ring) n (op P)
      (((dgYoneda (LargeScalar T.ring)).comp (Cochains (LargeScalar T.ring))
        (native_all_perfect_tests_restriction O L J R D T S).functor).dgMap n a))
      (DGFunctor.dgApp (LargeScalar T.ring) n (op ((perfectIntoQCoh O L J R S).obj P))
        ((dgYoneda (LargeScalar T.ring)).dgMap n a)) := by
  rw [EnrichedFunctor.comp_dgMap]
  exact (native_all_perfect_tests_restriction O L J R D T S).component_eq _ _ n _ (op P)

#print axioms native_all_perfect_tests_restriction
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.GeometricPerfectTestsRestriction
