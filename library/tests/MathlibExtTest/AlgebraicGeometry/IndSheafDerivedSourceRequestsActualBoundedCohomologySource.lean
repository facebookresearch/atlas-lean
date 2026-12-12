/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualBoundedCohomologySource

/-! # Tests for bounded cohomology of ind-sheaf complexes -/

open CategoryTheory Limits
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafBoundedTensorModels
open MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequests

attribute [local instance] HasDerivedCategory.standard

-- A complex concentrated in degree -1 has zero cohomology both below and above -1.
example (k : Type) [Field k] (X : TopCat.{0}) [CompactSheafSource k X] (A : _) :
    let F := DerivedCategory.Q.obj
      ((CochainComplex.singleFunctor _ (-1)).obj ((compactToInd k X).obj A))
    IsZero ((DerivedCategory.homologyFunctor _ (-2)).obj F) ∧
      IsZero ((DerivedCategory.homologyFunctor _ 0).obj F) := by
  let K := (CochainComplex.singleFunctor _ (-1)).obj ((compactToInd k X).obj A)
  exact ⟨(DerivedCategory.Q.obj K).isZero_of_isGE (-1) (-2) (by decide),
    (DerivedCategory.Q.obj K).isZero_of_isLE (-1) 0 (by decide)⟩

-- The provider applies to the fixed Q on an arbitrary object of the bounded source.
example (k : Type) [Field k] (X : TopCat.{0}) [CompactSheafSource k X]
    (K : (termwiseBounded k X).FullSubcategory) :
    IsBounded k X (DerivedCategory.Q.obj K.obj) :=
  (actual_bounded_cohomology_source k X).bounded K
