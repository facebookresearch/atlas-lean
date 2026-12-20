/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Monoidal.Closed.PresheafChosenExponential

/-!
# Consumers of chosen presheaf exponentials

The clients use any monoidal structure on presheaves and only a chosen internal hom for `F`,
with independent category object and morphism universes. They check both inverse equations and
restriction along a composite of arbitrary test-object maps; no Cartesian structure is needed.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped MonoidalCategory

universe v u w

namespace MathlibExtTest.CategoryTheory.Monoidal.Closed.PresheafChosenExponentialTests

variable {C : Type u} [Category.{v} C]
variable [MonoidalCategory (Cᵒᵖ ⥤ Type (max (max w u) v))]
variable (F G : Cᵒᵖ ⥤ Type (max (max w u) v))

-- The explicit presheaf and its restriction map do not assume Closed F.
example (Q : Cᵒᵖ) :
    (Functor.chosenExp.{v, u, w} F G).obj Q =
      (F ⊗ uliftYoneda.{max w u}.obj Q.unop ⟶ G) := rfl

example {Q R : Cᵒᵖ} (f : Q ⟶ R)
    (h : (Functor.chosenExp.{v, u, w} F G).obj Q) :
    (Functor.chosenExp.{v, u, w} F G).map f h =
      (F ◁ uliftYoneda.{max w u}.map f.unop) ≫ h := rfl

variable [Closed F]

example (Q : Cᵒᵖ) (x : ((ihom F).obj G).obj Q) :
    (Functor.expObjIsoChosenExp.{v, u, w} F G).hom.app Q x =
      MonoidalClosed.uncurry (uliftYonedaEquiv.{max w u}.symm x) :=
  Functor.expObjIsoChosenExp_hom_app_apply.{v, u, w} F G Q x

example (Q : Cᵒᵖ) (h : (Functor.chosenExp.{v, u, w} F G).obj Q) :
    (Functor.expObjIsoChosenExp.{v, u, w} F G).inv.app Q h =
      uliftYonedaEquiv.{max w u} (MonoidalClosed.curry h) :=
  Functor.expObjIsoChosenExp_inv_app_apply.{v, u, w} F G Q h

example (Q : Cᵒᵖ) (x : ((ihom F).obj G).obj Q) :
    (Functor.expObjIsoChosenExp.{v, u, w} F G).inv.app Q
      ((Functor.expObjIsoChosenExp.{v, u, w} F G).hom.app Q x) = x :=
  (Functor.expObjEquivChosenExpObj.{v, u, w} F G Q).left_inv x

example (Q : Cᵒᵖ) (h : (Functor.chosenExp.{v, u, w} F G).obj Q) :
    (Functor.expObjIsoChosenExp.{v, u, w} F G).hom.app Q
      ((Functor.expObjIsoChosenExp.{v, u, w} F G).inv.app Q h) = h :=
  (Functor.expObjEquivChosenExpObj.{v, u, w} F G Q).right_inv h

example {Q R S : Cᵒᵖ} (f : Q ⟶ R) (g : R ⟶ S) (x : ((ihom F).obj G).obj Q) :
    (Functor.expObjIsoChosenExp.{v, u, w} F G).hom.app S (((ihom F).obj G).map (f ≫ g) x) =
      (F ◁ uliftYoneda.{max w u}.map g.unop) ≫
        (F ◁ uliftYoneda.{max w u}.map f.unop) ≫
          (Functor.expObjIsoChosenExp.{v, u, w} F G).hom.app Q x := by
  rw [Functor.expObjIsoChosenExp_hom_naturality_apply.{v, u, w}, unop_comp,
    Functor.map_comp, MonoidalCategory.whiskerLeft_comp]
  exact Category.assoc _ _ _

example {Q R : Cᵒᵖ} (f : Q ⟶ R) (h : (Functor.chosenExp.{v, u, w} F G).obj Q) :
    ((ihom F).obj G).map f ((Functor.expObjIsoChosenExp.{v, u, w} F G).inv.app Q h) =
      (Functor.expObjIsoChosenExp.{v, u, w} F G).inv.app R
        ((F ◁ uliftYoneda.{max w u}.map f.unop) ≫ h) := by
  have hn := (Functor.expObjIsoChosenExp.{v, u, w} F G).inv.naturality f
  exact (congrArg (fun k ↦ k h) hn).symm

end MathlibExtTest.CategoryTheory.Monoidal.Closed.PresheafChosenExponentialTests
