/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.MorphismProperty.Factorization.FactorArrowComparisonsData

/-! Tests for natural comparison squares of supplied functorial factorizations. -/

set_option autoImplicit false

universe u v

open CategoryTheory
open CategoryTheory.MorphismProperty
open CategoryTheory.MorphismProperty.FunctorialFactorizationData

variable {C : Type u} [Category.{v} C] {W₁ W₂ : MorphismProperty C}

example (data : FunctorialFactorizationData W₁ W₂) {a b : Arrow C} (φ : a ⟶ b) :
    data.originalLeftFactorFunctor.map φ ≫ data.originalLeftFactorProjection.app b =
      data.originalLeftFactorProjection.app a ≫ φ :=
  data.originalLeftFactorProjection.naturality φ

example (data : FunctorialFactorizationData W₁ W₂) {a b : Arrow C} (φ : a ⟶ b) :
    φ ≫ data.originalRightFactorInclusion.app b =
      data.originalRightFactorInclusion.app a ≫ data.originalRightFactorFunctor.map φ :=
  data.originalRightFactorInclusion.naturality φ

example (data : FunctorialFactorizationData W₁ W₂) (a : Arrow C) :
    ((data.originalLeftFactorProjection ≫ data.originalRightFactorInclusion).app a).left ≫
      ((data.originalLeftFactorProjection ≫ data.originalRightFactorInclusion).app a).right =
        a.hom := by
  simp only [originalLeftFactorProjection_comp_originalRightFactorInclusion,
    originalFactorComparison_app_left, originalFactorComparison_app_right]
  exact data.fac_app (f := a)

example (data : FunctorialFactorizationData W₁ W₂) {a b : Arrow C} (φ : a ⟶ b) :
    data.originalLeftFactorFunctor.map φ ≫
        (data.originalLeftFactorProjection.app b ≫ data.originalRightFactorInclusion.app b) =
      (data.originalLeftFactorProjection.app a ≫ data.originalRightFactorInclusion.app a) ≫
        data.originalRightFactorFunctor.map φ := by
  simpa only [← NatTrans.comp_app,
    originalLeftFactorProjection_comp_originalRightFactorInclusion] using
    data.originalFactorComparison.naturality φ
