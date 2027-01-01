/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources

import MathlibExt.Algebra.Category.ModuleCat.Sheaf.GrothendieckAbelian
import MathlibExt.Algebra.Homology.KInjective.FunctorialResolution
import MathlibExt.AlgebraicGeometry.AlgebraicSpaceDerivedPullback

/-!
# K-injective models on the small étale site of an algebraic space

Given the site data `SiteSource X`, every object of the unbounded derived category of sheaves of
modules on the small étale site of `X` has a K-injective representative in that module category.
-/

open CategoryTheory CochainComplex
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Resolve this same actual geometric derived object in the native small étale module category. -/
public noncomputable def native_space_kinjective_model (X : SourceSpace.{u}) [SiteSource X]
    (E : Derived X) : KInjectiveSource E := by
  have : IsGrothendieckAbelian.{u} (Modules X) := by
    obtain ⟨ι, W, hW⟩ := exists_small_dense X
    exact SheafOfModules.isGrothendieckAbelian_of_isCoverDense (structureRing X)
      (Discrete.functor W)
  let K := DerivedCategory.Q.objPreimage E
  exact ⟨(kInjectiveResolutionFunctor (Modules X)).obj K, inferInstance,
    (asIso (DerivedCategory.Q.map ((kInjectiveResolutionInclusion (Modules X)).app K))).symm ≪≫
      DerivedCategory.Q.objObjPreimageIso E⟩
