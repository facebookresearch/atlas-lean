/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DGCategoryTraceMap

/-!
# Tests for the induced mixed trace map

Fix a DG functor over a field and mixed trace models for its source and target.
-/

open CategoryTheory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.Algebra.Homology.DGCategoryCyclicBarModels
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

universe u
variable {k : Type u} [Field k] {C D : DGCat k} (f : C ⟶ D)
    (M : TraceMixedModel C) (N : TraceMixedModel D)

/-- For a DG functor over a field and given mixed trace models, the induced map acts
on every summand in every cochain degree by the bar map, including in bar degree zero. -/
example (r : ℤ) (n : ℕ) (x : TraceSummand C r n) :
    (N.total.termIso r).hom (((dg_category_trace_map k C D f M N).map.f r)
      ((M.total.termIso r).inv (includeTrace C r n x))) =
    includeTrace D r n (((barMap f n).f (r + (n : ℤ))).hom x) := by
  have h := (dg_category_trace_map k C D f M N).term_eq r
  rw [← ConcreteCategory.comp_apply, h, ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  exact DirectSum.toModule_lof k n x

/-- For a DG functor over a field and given mixed trace models, the weight-zero map
intertwines the Connes operators from any degree `r` to degree `r - 1`. -/
example (r : ℤ) :
    ((traceMixedMap (dg_category_trace_map k C D f M N)).map 0).f r ≫
      N.connes.v r (r - 1) (by omega) =
    M.connes.v r (r - 1) (by omega) ≫ (dg_category_trace_map k C D f M N).map.f (r - 1) :=
  (dg_category_trace_map k C D f M N).connes_comm r (r - 1) (by omega)
