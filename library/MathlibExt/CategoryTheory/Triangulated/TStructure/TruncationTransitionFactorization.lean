/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# The canonical transition through double lower truncation

For `a ≤ b`, the map `τ≥a X → τ≥b X` is the projection to
`τ≥b(τ≥a X)` followed by the inverse of the truncated projection from `X`.
The latter map is invertible by the truncation theorem. The equality
is proved from the truncation universal property, retaining the canonical map.
-/

@[expose] public noncomputable section

namespace CategoryTheory.TStructure

universe u v

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (t : TStructure C)

/-- The canonical lower-truncation transition equals the factorization
through the doubly truncated object and its earned inverse projection. -/
theorem natTransTruncGEOfLE_factor_through_double_truncation
    (a b : ℤ) (hab : a ≤ b) (X : C) :
    letI := t.isIso_truncGE_map_truncGEπ_app b a hab X
    (t.truncGEπ b).app ((t.truncGE a).obj X) ≫
      inv ((t.truncGE b).map ((t.truncGEπ a).app X)) =
        (t.natTransTruncGEOfLE a b hab).app X := by
  letI := t.isIso_truncGE_map_truncGEπ_app b a hab X
  letI hge : t.IsGE ((t.truncGE b).obj X) a := t.isGE_of_ge _ a b hab
  apply t.from_truncGE_obj_ext
  rw [← Category.assoc, (t.truncGEπ b).naturality ((t.truncGEπ a).app X),
    Category.assoc, IsIso.hom_inv_id, Category.comp_id,
    t.π_natTransTruncGEOfLE_app a b hab X]

end CategoryTheory.TStructure
