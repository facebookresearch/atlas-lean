/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Sites.Point.SkyscraperGerms

/-!
# The unit of the geometric-stalk adjunction

The coordinates of the unit into a skyscraper sheaf are the canonical
maps into the stalk colimit. The formula uses the stalk/skyscraper hom-equivalence. The counit
reads the coordinate indexed by the chosen point of a neighborhood:
`toPresheafFiber_skyscraperSheafAdjunction_counit` in
`MathlibExt.CategoryTheory.Sites.Point.Mates`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v uA vA w

namespace CategoryTheory.GrothendieckTopology.Point

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (Φ : J.Point.{w}) {A : Type uA} [Category.{vA} A]
  [HasProducts.{w} A] [HasColimitsOfSize.{w, w} A]

/-- Transposing a map from the stalk gives its value on each section
representative as a coordinate of the skyscraper sheaf. -/
@[reassoc]
theorem skyscraperSheafAdjunction_homEquiv_app_π {F : Sheaf J A} {M : A}
    (f : Φ.sheafFiber.obj F ⟶ M) (X : C) (x : Φ.fiber.obj X) :
    ((Φ.skyscraperSheafAdjunction.homEquiv F M) f).hom.app (op X) ≫
        Pi.π (fun (_ : Φ.fiber.obj X) ↦ M) x =
      Φ.toPresheafFiber X x F.obj ≫ f := by
  have h : ((Φ.skyscraperSheafAdjunction.homEquiv F M) f).hom =
      Φ.skyscraperPresheafHomEquiv f :=
    Φ.skyscraperSheafAdjunction_homEquiv_apply_hom f
  exact (congrArg (fun g : F.obj ⟶ Φ.skyscraperPresheaf M ↦
      g.app (op X) ≫ Pi.π (fun (_ : Φ.fiber.obj X) ↦ M) x) h).trans
    (Φ.skyscraperPresheafHomEquiv_app_π f X x)

end CategoryTheory.GrothendieckTopology.Point
