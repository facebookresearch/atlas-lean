/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCategoryNegativeTraceMap

/-!
# Tests for the negative-cyclic trace map of a DG functor
-/

namespace MathlibExtTest.Algebra.Homology.DGCategoryNegativeTraceMap

open _root_.CategoryTheory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

universe u

variable {k : Type u} [Field k] {C D : DGCat k} {f : C ⟶ D}
  {M : TraceMixedModel C} {N : TraceMixedModel D} (F : TraceMapModel f M N)
  (P : NegativeTraceModel M) (Q : NegativeTraceModel N)

/-- The `i`th output coefficient uses precisely the `i`th input coefficient. -/
example (n : ℤ) (x : P.complex.X n) (i : ℕ) :
    (Q.termIso n).hom ((dg_category_negative_trace_map k C D f M N F P Q).map.f n x) i =
      F.map.f (n - 2 * i) ((P.termIso n).hom x i) := by
  have h := (dg_category_negative_trace_map k C D f M N F P Q).normalized n
  exact congrFun (ConcreteCategory.congr_hom h x) i

end MathlibExtTest.Algebra.Homology.DGCategoryNegativeTraceMap
