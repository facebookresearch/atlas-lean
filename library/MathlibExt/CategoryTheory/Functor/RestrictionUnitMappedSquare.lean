/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.EpiMono

/-!
# Unit transport across a comparison square
-/

public section

namespace CategoryTheory.Functor

variable {D : Type*} [Category* D]
variable {E : Type*} [Category* E]

/-- Transport the units across the mapped square and cancel the target comparison. This is
`CategoryTheory.cube_lemma_of_mono` for the cube with the comparison squares as faces. -/
theorem restrictionUnit_of_mapped_square {K L K' L' A A' : E}
    (a : K ⟶ L) (bK : K ⟶ K') (e : L ≅ L') (r : K' ⟶ L')
    (u : A ⟶ K) (v : A' ⟶ L) (x : A ⟶ A') (u' : A ⟶ K') (v' : A' ⟶ L')
    (hMap : a ≫ e.hom = bK ≫ r) (hu : u ≫ bK = u') (hv : v ≫ e.hom = v')
    (hSquare : u' ≫ r = x ≫ v') : u ≫ a = x ≫ v :=
  cube_lemma_of_mono (𝟙 A) bK (𝟙 A') e.hom u u' v v' x x a r
    (hu.trans (Category.id_comp u').symm) (hv.trans (Category.id_comp v').symm)
    ((Category.comp_id x).trans (Category.id_comp x).symm) hMap hSquare

end CategoryTheory.Functor
