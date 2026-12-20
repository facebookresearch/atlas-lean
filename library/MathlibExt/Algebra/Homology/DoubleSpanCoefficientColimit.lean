/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.FourTermCoefficientColimitBoundary
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# The double-span colimit of identity coefficient functors

Both coefficient arrows are multiplication by an integer on the identity functor.
Evaluation identifies their colimit with the native pushout of the same scalar map on
each object. The canonical injection laws retain the original coefficients and supply
coordinate charts for detecting finite-colimit kernel loss.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe v u

namespace CategoryTheory

open Limits

variable (C : Type u) [Category.{v} C] [Abelian C] (n : ℤ)

/-- The two identity-coefficient arrows are the same integer endomorphism. -/
def doubleSpanCoefficients : WalkingSpan ⥤ (C ⥤ C) :=
  span (n • 𝟙 (𝟭 C)) (n • 𝟙 (𝟭 C))

/-- The objectwise coefficient colimit is built with the native colimit functor. -/
def doubleSpanColimitCoefficient : C ⥤ C :=
  (doubleSpanCoefficients C n).flip ⋙ colim (J := WalkingSpan) (C := C)

/-- Each original coefficient object is the additive identity functor. -/
instance doubleSpanCoefficients_obj_additive (j : WalkingSpan) :
    ((doubleSpanCoefficients C n).obj j).Additive := by
  rcases j with (_ | _ | _)
  all_goals change (𝟭 C).Additive; infer_instance

/-- The native coefficient colimit is additive by objectwise additivity and colimit additivity. -/
instance doubleSpanColimitCoefficient_additive : (doubleSpanColimitCoefficient C n).Additive := by
  dsimp only [doubleSpanColimitCoefficient]
  infer_instance

/-- The actual object of the coefficient colimit is the scalar double-span pushout. -/
def doubleSpanColimitObjectIso (X : C) :
    (doubleSpanColimitCoefficient C n).obj X ≅ pushout (n • 𝟙 X) (n • 𝟙 X) :=
  (colim (J := WalkingSpan) (C := C)).mapIso
    (spanCompIso ((evaluation C C).obj X) (n • 𝟙 (𝟭 C)) (n • 𝟙 (𝟭 C)))

/-- The left coefficient injection is the original left scalar-pushout injection. -/
@[reassoc]
theorem doubleSpanColimitObjectIso_left (X : C) :
    colimit.ι ((doubleSpanCoefficients C n).flip.obj X) WalkingSpan.left ≫
        (doubleSpanColimitObjectIso C n X).hom = pushout.inl (n • 𝟙 X) (n • 𝟙 X) := by
  change colimit.ι _ WalkingSpan.left ≫
    (colim (J := WalkingSpan) (C := C)).map _ = _
  rw [colimit.ι_map]
  simp only [spanCompIso_app_left, Iso.refl_hom, Category.id_comp]

/-- The right coefficient injection is the original right scalar-pushout injection. -/
@[reassoc]
theorem doubleSpanColimitObjectIso_right (X : C) :
    colimit.ι ((doubleSpanCoefficients C n).flip.obj X) WalkingSpan.right ≫
        (doubleSpanColimitObjectIso C n X).hom = pushout.inr (n • 𝟙 X) (n • 𝟙 X) := by
  change colimit.ι _ WalkingSpan.right ≫
    (colim (J := WalkingSpan) (C := C)).map _ = _
  rw [colimit.ι_map]
  simp only [spanCompIso_app_right, Iso.refl_hom, Category.id_comp]

/-- Object maps of the coefficient colimit retain the left original map before the pushout chart. -/
@[reassoc]
theorem doubleSpanColimitCoefficient_map_left {X Y : C} (f : X ⟶ Y) :
    colimit.ι ((doubleSpanCoefficients C n).flip.obj X) WalkingSpan.left ≫
        (doubleSpanColimitCoefficient C n).map f ≫
          (doubleSpanColimitObjectIso C n Y).hom = f ≫ pushout.inl (n • 𝟙 Y) (n • 𝟙 Y) := by
  rw [← Category.assoc, colimit.ι_map, Category.assoc, doubleSpanColimitObjectIso_left]
  rfl

/-- Object maps of the coefficient colimit retain the right original map before the pushout
chart. -/
@[reassoc]
theorem doubleSpanColimitCoefficient_map_right {X Y : C} (f : X ⟶ Y) :
    colimit.ι ((doubleSpanCoefficients C n).flip.obj X) WalkingSpan.right ≫
        (doubleSpanColimitCoefficient C n).map f ≫
          (doubleSpanColimitObjectIso C n Y).hom = f ≫ pushout.inr (n • 𝟙 Y) (n • 𝟙 Y) := by
  rw [← Category.assoc, colimit.ι_map, Category.assoc, doubleSpanColimitObjectIso_right]
  rfl

end CategoryTheory
