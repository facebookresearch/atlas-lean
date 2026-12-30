/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGHomogeneousShiftComparison

/-!
# Test the signs of the graded shift comparisons
-/

open CategoryTheory
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGHomogeneousShiftComparison

universe u

-- At degree one both enriched composites are negative identities.
example {k : Type u} [Field k] {C : DGCat k} {M : RightModule k C}
    (S : ModuleShiftModel M 1) :
    ∃ (a : DGHom k 1 S.module M) (b : DGHom k (-1) M S.module),
      dgDifferential k 1 a = 0 ∧
      dgComp k a b (add_neg_cancel _) = -dgId k S.module ∧
      dgComp k b a (neg_add_cancel _) = -dgId k M := by
  obtain ⟨a, ha, _, b, e, d⟩ := exists_comparison S
  refine ⟨a, b, ha, ?_, ?_⟩
  · simpa only [one_mul, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul] using e
  · simpa only [mul_one, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul] using d
