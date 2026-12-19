/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.AddCommGrpYoneda

/-!
# Tests for the additive Yoneda presheaf
-/

open CategoryTheory
open scoped CategoryTheory.AddMonObj

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {B X Y Z : C} [AddGrpObj B] [IsCommAddMonObj B]

-- The existing additive structure on the Hom groups is the one used by precomposition.
example (f : X ⟶ Y) (a b : Y ⟶ B) :
    (yonedaAddCommGrpObj B).map f.op (a + b) = (f ≫ a) + (f ≫ b) := by
  calc
    _ = (yonedaAddCommGrpObj B).map f.op a + (yonedaAddCommGrpObj B).map f.op b :=
      ((yonedaAddCommGrpObj B).map f.op).hom.map_add a b
    _ = _ := rfl

example (f : X ⟶ Y) (g : Y ⟶ Z) (c : Z ⟶ B) :
    (yonedaAddCommGrpObj B).map (f ≫ g).op c = f ≫ (yonedaAddCommGrpObj B).map g.op c := by
  rw [yonedaAddCommGrpObj_map_apply, yonedaAddCommGrpObj_map_apply]
  exact Category.assoc _ _ _
