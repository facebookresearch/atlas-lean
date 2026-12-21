/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGCoproductFunctor

/-!
# Tests for combining DG functors

Check both strict restrictions and that combining the inclusions cannot collapse
the two summands to a single object.
-/

open CategoryTheory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGMoritaCospanModels
open WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

universe u

variable {k : Type u} [Field k] {A B X : DGCat k} (P : DGCoproductModel A B)
  (f : A ⟶ X) (g : B ⟶ X)

example : P.inl ≫ (dg_category_coproduct_functor k A B X P f g).functor = f :=
  (dg_category_coproduct_functor k A B X P f g).inl_eq

example : P.inr ≫ (dg_category_coproduct_functor k A B X P f g).functor = g :=
  (dg_category_coproduct_functor k A B X P f g).inr_eq

example (a : A) (b : B) :
    (dg_category_coproduct_functor k A B X P f g).functor.map (P.inl.obj a) (P.inr.obj b) = 0 :=
  (P.cross_zero a b).1.eq_of_src _ _

example (a : A) (b : B) :
    let F := (dg_category_coproduct_functor k A B P.category P P.inl P.inr).functor
    F.obj (P.inl.obj a) ≠ F.obj (P.inr.obj b) := by
  let D := dg_category_coproduct_functor k A B P.category P P.inl P.inr
  change (P.inl ≫ D.functor).obj a ≠ (P.inr ≫ D.functor).obj b
  rw [D.inl_eq, D.inr_eq]
  intro h
  have he := congrArg P.objects h
  rw [P.inl_object, P.inr_object] at he
  contradiction
