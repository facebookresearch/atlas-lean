/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SpaceChartScalars

/-! # The scalar action on the rank-one free sheaf -/

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources

universe u

variable (X : SourceSpace.{u}) [SiteSource X] (A : CommRingCat.{u})
  (π : X.sheaf ⟶ represented.obj (Spec A))

example (r : LargeScalar A) (U : EtaleChart X) :
    letI := (native_space_scalar_linearity X A π).linear
    let M := SheafOfModules.unit (structureRing X)
    ((r • 𝟙 M).val.app (op U)).hom (1 : (structurePresheaf X).obj (op U)) =
      chartScalarMap A π U r.down := by
  let M := SheafOfModules.unit (structureRing X)
  exact ((native_space_scalar_linearity X A π).normalized M M (𝟙 M) r U
    (1 : (structurePresheaf X).obj (op U))).trans (mul_one (chartScalarMap A π U r.down))
