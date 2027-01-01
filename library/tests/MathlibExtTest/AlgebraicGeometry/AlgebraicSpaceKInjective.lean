/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AlgebraicSpaceKInjective

/-! # Tests for K-injective models of complexes on algebraic spaces -/

open CategoryTheory MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites

universe u

attribute [local instance] HasDerivedCategory.standard

variable (X : SourceSpace.{u}) [SiteSource X] (E : Derived X)

example (K : CochainComplex (Modules X) ℤ) (hK : K.Acyclic)
    (f : K ⟶ (native_space_kinjective_model X E).complex) : Nonempty (Homotopy f 0) :=
  (native_space_kinjective_model X E).injective.nonempty_homotopy_zero f hK

noncomputable example (F : Derived X) :
    (F ⟶ DerivedCategory.Q.obj (native_space_kinjective_model X E).complex) ≃ (F ⟶ E) :=
  Iso.homCongr (Iso.refl F) (native_space_kinjective_model X E).realization
