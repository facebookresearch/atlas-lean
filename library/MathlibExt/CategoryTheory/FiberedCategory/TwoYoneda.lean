/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Evaluation at the identity for functors out of a slice category

For a category `𝒮` and an object `U` of `𝒮`, the slice category `𝒮/U` of arrows into `U`,
together with the forgetful functor to `𝒮`, is a category over `𝒮` (`slice U`). For a functor
`p : 𝒳 ⥤ 𝒮`, this module sets up the functors `𝒮/U ⥤ 𝒳` over `𝒮` (Mathlib's based functors,
whose morphisms are the natural transformations with components over identities), the cartesian
ones among them (`IsCartesianFunctor`, `CartesianFunctor`), and evaluation at the object
`𝟙 U` of `𝒮/U`, which lands in the fiber `p.Fiber U` (`evalId`, `cartesianEvalId`). These are
the objects in the 2-Yoneda lemma for fibered categories.
-/

@[expose] public section

namespace MathlibExt.CategoryTheory.TwoYoneda

open _root_.CategoryTheory _root_.CategoryTheory.Functor

universe v₁ u₁ v₂ u₂ v₃ u₃

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮]

-- The slice category `𝒮/U` of arrows into `U`, a category over `𝒮` through the forgetful
-- functor `Over.forget U`: the category fibered in sets that represents `U`.
abbrev slice (U : 𝒮) : BasedCategory 𝒮 :=
  BasedCategory.ofFunctor (Over.forget U)

-- The object `𝟙 U` of the slice category `𝒮/U`.
abbrev idObj (U : 𝒮) : (slice U).obj :=
  Over.mk (𝟙 U)

-- A functor over `𝒮` is cartesian when it sends every cartesian arrow to a cartesian arrow.
def IsCartesianFunctor {𝒜 : BasedCategory.{v₂, u₂} 𝒮} {ℬ : BasedCategory.{v₃, u₃} 𝒮}
    (F : 𝒜 ⥤ᵇ ℬ) : Prop :=
  ∀ ⦃R S : 𝒮⦄ ⦃a b : 𝒜.obj⦄ (f : R ⟶ S) (φ : a ⟶ b),
    𝒜.p.IsCartesian f φ → ℬ.p.IsCartesian f (F.map φ)

-- The category of cartesian functors over `𝒮`, the 1-morphisms of fibered categories, with the
-- natural transformations over identities as morphisms.
abbrev CartesianFunctor (𝒜 : BasedCategory.{v₂, u₂} 𝒮) (ℬ : BasedCategory.{v₃, u₃} 𝒮) :=
  ObjectProperty.FullSubcategory (fun F : 𝒜 ⥤ᵇ ℬ => IsCartesianFunctor F)

variable {𝒳 : Type u₂} [Category.{v₂} 𝒳]

-- Evaluation at `𝟙 U`: a functor `G : 𝒮/U ⥤ 𝒳` over `𝒮` goes to `G(𝟙 U)`, which lies over `U`,
-- and a morphism of such functors goes to its component at `𝟙 U`, which lies over `𝟙 U`.
def evalId (p : 𝒳 ⥤ 𝒮) (U : 𝒮) : (slice U ⥤ᵇ BasedCategory.ofFunctor p) ⥤ p.Fiber U where
  obj G := Fiber.mk (p := p) (a := G.obj (idObj U)) (G.w_obj (idObj U))
  map {G H} α :=
    @Fiber.homMk _ _ _ _ p U _ _ (α.toNatTrans.app (idObj U))
      (α.isHomLift (a := idObj U) (S := U) rfl : IsHomLift p (𝟙 U) (α.toNatTrans.app (idObj U)))
  map_id G := by
    apply Fiber.hom_ext
    rfl
  map_comp α β := by
    apply Fiber.hom_ext
    rfl

-- Evaluation at `𝟙 U`, restricted to the cartesian functors `𝒮/U ⥤ 𝒳` over `𝒮`.
def cartesianEvalId (p : 𝒳 ⥤ 𝒮) (U : 𝒮) :
    CartesianFunctor (slice U) (BasedCategory.ofFunctor p) ⥤ p.Fiber U :=
  ObjectProperty.ι _ ⋙ evalId p U

attribute [nolint docBlame] slice idObj IsCartesianFunctor CartesianFunctor evalId
  cartesianEvalId

end MathlibExt.CategoryTheory.TwoYoneda
