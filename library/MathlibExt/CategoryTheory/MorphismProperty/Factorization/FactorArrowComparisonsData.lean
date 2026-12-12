/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.MorphismProperty.Factorization.FactorArrowFunctorsData

/-!
# Natural comparison squares for supplied functorial factorizations

The first factor projects naturally to the original arrow, and the original arrow includes
naturally into the second factor. Their composite is the comparison square whose components
are the supplied inclusion and projection. All three natural transformations use the original
factorization data, with no additional choice.
-/

@[expose] public section

set_option autoImplicit false

universe u v

open CategoryTheory

namespace CategoryTheory.MorphismProperty.FunctorialFactorizationData

variable {C : Type u} [Category.{v} C] {W₁ W₂ : MorphismProperty C}

/-- The comparison from the left factor to `a` has components `𝟙 a.left` and `data.p.app a`. -/
@[simps! app_left app_right]
def originalLeftFactorProjection (data : FunctorialFactorizationData W₁ W₂) :
    data.originalLeftFactorFunctor ⟶ 𝟭 (Arrow C) where
  app a := Arrow.homMk (𝟙 a.left) (data.p.app a) (by
    change 𝟙 a.left ≫ a.hom = data.i.app a ≫ data.p.app a
    rw [Category.id_comp, data.fac_app])
  naturality a b φ := by
    apply Arrow.hom_ext
    · change φ.left ≫ 𝟙 b.left = 𝟙 a.left ≫ φ.left
      simp only [Category.comp_id, Category.id_comp]
    · exact data.p.naturality φ

/-- The comparison from `a` to the right factor has components `data.i.app a` and `𝟙 a.right`. -/
@[simps! app_left app_right]
def originalRightFactorInclusion (data : FunctorialFactorizationData W₁ W₂) :
    𝟭 (Arrow C) ⟶ data.originalRightFactorFunctor where
  app a := Arrow.homMk (data.i.app a) (𝟙 a.right) (by
    change data.i.app a ≫ data.p.app a = a.hom ≫ 𝟙 a.right
    rw [Category.comp_id, data.fac_app])
  naturality a b φ := by
    apply Arrow.hom_ext
    · exact data.i.naturality φ
    · change φ.right ≫ 𝟙 b.right = 𝟙 a.right ≫ φ.right
      simp only [Category.comp_id, Category.id_comp]

/-- The comparison from the left factor to the right factor has components `data.i.app a` and
`data.p.app a`. -/
@[simps! app_left app_right]
def originalFactorComparison (data : FunctorialFactorizationData W₁ W₂) :
    data.originalLeftFactorFunctor ⟶ data.originalRightFactorFunctor where
  app a := Arrow.homMk (data.i.app a) (data.p.app a) rfl
  naturality a b φ := by
    apply Arrow.hom_ext
    · exact data.i.naturality φ
    · exact data.p.naturality φ

/-- `data.originalLeftFactorProjection ≫ data.originalRightFactorInclusion =
data.originalFactorComparison` as natural transformations of Arrow functors. -/
@[simp]
theorem originalLeftFactorProjection_comp_originalRightFactorInclusion
    (data : FunctorialFactorizationData W₁ W₂) :
    data.originalLeftFactorProjection ≫ data.originalRightFactorInclusion =
      data.originalFactorComparison := by
  apply NatTrans.ext
  funext a
  apply Arrow.hom_ext
  · change 𝟙 a.left ≫ data.i.app a = data.i.app a
    exact Category.id_comp _
  · change data.p.app a ≫ 𝟙 a.right = data.p.app a
    exact Category.comp_id _

end CategoryTheory.MorphismProperty.FunctorialFactorizationData
