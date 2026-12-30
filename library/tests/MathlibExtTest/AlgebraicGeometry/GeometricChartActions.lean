/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.GeometricChartActions

/-! Test the restricted action on a homogeneous cochain, including nonzero degrees. -/

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.DGSource
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources

universe u

example {X : SourceSpace.{u}} [SiteSource X] {k A : CommRingCat.{u}}
    (π : X.sheaf ⟶ represented.obj (Spec A)) (f : k ⟶ A)
    (S : ScalarLinearitySource k (π ≫ represented.map (Spec.map f)))
    {M N : geometricDG S} {n : ℤ} (z : DGHom (LargeScalar k) n M N) (r : k) :
    dgComp (LargeScalar k) (chartAction π S M (f r)) z (zero_add n) =
      (ULift.up r : LargeScalar k) • z := by
  rw [chartAction_base, smul_dgComp, dgId_dgComp]
