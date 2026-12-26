/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Functor.Category

/-!
# Composition with a coefficient morphism after applying a functor
-/

public section

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C]
variable {D : Type*} [Category* D]
variable {E : Type*} [Category* E]

/-- Map the restriction with its appended morphism as the two mapped components: two uses of
`CategoryTheory.Functor.map_comp`. -/
theorem map_restriction_append_coefficient (R : C ⥤ D) (H : D ⥤ E)
    {K L M : C} {S : D} (z : S ⟶ R.obj K) (p : K ⟶ L) (t : L ⟶ M) :
    H.map (z ≫ R.map (p ≫ t)) = H.map (z ≫ R.map p) ≫ H.map (R.map t) := by
  have h : z ≫ R.map (p ≫ t) = (z ≫ R.map p) ≫ R.map t :=
    (congrArg (fun q => z ≫ q) (R.map_comp p t)).trans
      (Category.assoc z (R.map p) (R.map t)).symm
  exact (H.congr_map h).trans (H.map_comp (z ≫ R.map p) (R.map t))

end CategoryTheory.Functor
