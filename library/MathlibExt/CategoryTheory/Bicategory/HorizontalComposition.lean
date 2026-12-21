/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.Products.Associator

/-!
# Horizontal composition in a bicategory

This module packages ordinary horizontal composition as a functor and the
original bicategory associator as a natural isomorphism between the two
three-variable composites. It is independent of strictification.
-/

@[expose] public section

namespace CategoryTheory.Bicategory

open scoped CategoryTheory.Prod

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- The actual ordinary horizontal-composition functor, with the source second
factor and target first factor in its right-first two-cell map. -/
def horizontalCompFunctor (a b c : B) : ((a ⟶ b) × (b ⟶ c)) ⥤ (a ⟶ c) :=
  Functor.uncurry.obj (Bicategory.precomposing a b c)

@[simp]
theorem horizontalCompFunctor_obj (a b c : B) (X : (a ⟶ b) × (b ⟶ c)) :
    (horizontalCompFunctor a b c).obj X = X.1 ≫ X.2 :=
  rfl

@[simp]
theorem horizontalCompFunctor_map (a b c : B)
    {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g') :
    (horizontalCompFunctor a b c).map (η ×ₘ θ) = (η ▷ g) ≫ (f' ◁ θ) :=
  rfl

/-- Left-associated horizontal composition on the right-associated triple
product of the original hom-categories. -/
def horizontalAssocLeftFunctor (a b c d : B) :
    (a ⟶ b) × (b ⟶ c) × (c ⟶ d) ⥤ (a ⟶ d) :=
  prod.inverseAssociator (a ⟶ b) (b ⟶ c) (c ⟶ d) ⋙
    (horizontalCompFunctor a b c).prod (𝟭 (c ⟶ d)) ⋙
      horizontalCompFunctor a c d

/-- Right-associated horizontal composition on the same triple product. -/
def horizontalAssocRightFunctor (a b c d : B) :
    (a ⟶ b) × (b ⟶ c) × (c ⟶ d) ⥤ (a ⟶ d) :=
  (𝟭 (a ⟶ b)).prod (horizontalCompFunctor b c d) ⋙
    horizontalCompFunctor a b d

/-- The full three-variable associator natural isomorphism of the original
bicategory, natural for arbitrary original two-cells in all three factors. -/
def horizontalAssociatorNatIso (a b c d : B) :
    horizontalAssocLeftFunctor a b c d ≅ horizontalAssocRightFunctor a b c d :=
  NatIso.ofComponents (fun X => α_ X.1 X.2.1 X.2.2) (by
    intro X Y f
    dsimp [horizontalAssocLeftFunctor, horizontalAssocRightFunctor, horizontalCompFunctor,
      Bicategory.precomposing, Bicategory.precomp]
    simp only [Category.assoc]
    change
      (((f.1 ▷ X.2.1) ≫ (Y.1 ◁ f.2.1)) ▷ X.2.2) ≫
          ((Y.1 ≫ Y.2.1) ◁ f.2.2) ≫ (α_ Y.1 Y.2.1 Y.2.2).hom =
        (α_ X.1 X.2.1 X.2.2).hom ≫
          (f.1 ▷ (X.2.1 ≫ X.2.2)) ≫
          (Y.1 ◁ ((f.2.1 ▷ X.2.2) ≫ (Y.2.1 ◁ f.2.2)))
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [associator_naturality_right,
      associator_naturality_middle_assoc, associator_naturality_left_assoc])

@[simp]
theorem horizontalAssociatorNatIso_app (a b c d : B)
    (X : (a ⟶ b) × (b ⟶ c) × (c ⟶ d)) :
    (horizontalAssociatorNatIso a b c d).app X = α_ X.1 X.2.1 X.2.2 := by
  apply Iso.ext
  rfl

@[simp]
theorem horizontalAssociatorNatIso_hom_app (a b c d : B)
    (X : (a ⟶ b) × (b ⟶ c) × (c ⟶ d)) :
    (horizontalAssociatorNatIso a b c d).hom.app X = (α_ X.1 X.2.1 X.2.2).hom :=
  rfl

@[simp]
theorem horizontalAssociatorNatIso_inv_app (a b c d : B)
    (X : (a ⟶ b) × (b ⟶ c) × (c ⟶ d)) :
    (horizontalAssociatorNatIso a b c d).inv.app X = (α_ X.1 X.2.1 X.2.2).inv :=
  rfl

end CategoryTheory.Bicategory
