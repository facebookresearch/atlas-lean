/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCategoryNegativeProjection

/-!
# Tests for the negative-cyclic projection of a DG category
-/

@[expose] public section

namespace MathlibExtTest.Algebra.Homology.DGCategoryNegativeProjection

open _root_.CategoryTheory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

universe u

variable {k : Type u} [Field k] {C : DGCat k} {M : TraceMixedModel C}
  (N : NegativeTraceModel M)

/-- In every degree the projection is the `u^0` coefficient of the product term. -/
example (r : ℤ) :
    (dg_category_negative_projection k C M N).map.f r =
      (N.termIso r).hom ≫ coefficientZero M r :=
  rfl

/-- The projection reads off the `u^0` coefficient of an element of the product. -/
example (r : ℤ) (x : N.complex.X r) :
    (dg_category_negative_projection k C M N).map.f r x =
      MathlibExt.Algebra.Homology.DGCyclicMixedModels.degreeCast M.total.complex
        (by omega : r - 2 * ((0 : ℕ) : ℤ) = r) ((N.termIso r).hom x 0) :=
  rfl

/-- The projection is a cochain map, so it commutes with the differentials. -/
example (r : ℤ) :
    (dg_category_negative_projection k C M N).map.f r ≫ M.total.complex.d r (r + 1) =
      N.complex.d r (r + 1) ≫ (dg_category_negative_projection k C M N).map.f (r + 1) :=
  (dg_category_negative_projection k C M N).map.comm r (r + 1)

end MathlibExtTest.Algebra.Homology.DGCategoryNegativeProjection
