/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DGCategoryCoproduct
import Batteries.Tactic.Lint

/-! Tests for the object inclusions and Hom complexes of the disjoint DG coproduct. -/

namespace MathlibExtTest.AlgebraicGeometry.DGCategoryCoproduct

open CategoryTheory Limits
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

universe u

variable {k : Type u} [Field k] (A B : DGCat k)

-- No object of the left summand can be identified with an object of the right.
example (a : A) (b : B) :
    (dg_category_coproduct k A B).inl.obj a ≠ (dg_category_coproduct k A B).inr.obj b := by
  let P := dg_category_coproduct k A B
  intro h
  have he := congrArg P.objects h
  rw [P.inl_object, P.inr_object] at he
  cases he

-- Each inclusion acts by the identity on its native Hom complex.
example (a a' : A) : (dg_category_coproduct k A B).inl.map a a' = 𝟙 (dgHomComplex k a a') := rfl

example (b b' : B) : (dg_category_coproduct k A B).inr.map b b' = 𝟙 (dgHomComplex k b b') := rfl

-- Both mixed Hom complexes are the zero complex, not just acyclic complexes.
example (a : A) (b : B) :
    let P := dg_category_coproduct k A B
    dgHomComplex k (P.inl.obj a) (P.inr.obj b) = HomologicalComplex.zero ∧
      dgHomComplex k (P.inr.obj b) (P.inl.obj a) = HomologicalComplex.zero := ⟨rfl, rfl⟩

#print axioms WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted.dg_category_coproduct
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.DGCategoryCoproduct

end MathlibExtTest.AlgebraicGeometry.DGCategoryCoproduct
