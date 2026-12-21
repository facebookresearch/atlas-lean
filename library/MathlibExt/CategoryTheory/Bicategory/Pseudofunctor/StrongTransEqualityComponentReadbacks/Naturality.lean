/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransEqualityComponentReadbacks

/-!
# The whole naturality Iso of the existing equality component transport

The proved component equalities retain the original entire naturality
isomorphism, including its dependent endpoints.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wB vB uB

/-- The existing equality component transport retains the original whole naturality Iso. -/
theorem equalityComponent_naturality_heq
    {A : Type uA} [Bicategory.{wA, vA} A]
    {B : Type uB} [Bicategory.{wB, vB} B]
    {F G : A ⥤ᵖ B} (eta : StrongTrans F G)
    (c : ∀ a : A, F.obj a ⟶ G.obj a) (h : ∀ a, eta.app a = c a)
    {a b : A} (f : a ⟶ b) :
    HEq (eta.naturality f) ((equalityComponent eta c h).naturality f) := by
  have hApp : eta.app = c := funext h
  cases hApp
  apply heq_of_eq
  apply Iso.ext
  dsimp only [equalityComponent, componentTransport, componentTransportNaturality,
    Iso.trans, Iso.symm, Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso]
  simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv, Bicategory.whiskerLeft_id,
    Bicategory.id_whiskerRight, Category.id_comp, Category.comp_id]

end CategoryTheory.Pseudofunctor.StrongTrans
