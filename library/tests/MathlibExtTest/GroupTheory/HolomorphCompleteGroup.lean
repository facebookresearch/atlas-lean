/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HolomorphCompleteGroup
import Mathlib.Algebra.Group.PUnit

/-- The holomorph of the trivial group is the trivial group squared. -/
example : Nonempty (Unit ⋊[MonoidHom.id (MulAut Unit)] MulAut Unit ≃* Unit × Unit) :=
  SemidirectProduct.nonempty_holomorph_mulEquiv_prod_of_complete (Subsingleton.elim _ _)
    (fun _ => ⟨(), Subsingleton.elim _ _⟩)

/-- For a complete group, the holomorph has the cardinality of `G × G`. -/
example {G : Type*} [Group G] (hZ : Subgroup.center G = ⊥)
    (hinn : ∀ φ : MulAut G, ∃ a : G, φ = MulAut.conj a) :
    Nat.card (G ⋊[MonoidHom.id (MulAut G)] MulAut G) = Nat.card (G × G) := by
  obtain ⟨e⟩ := SemidirectProduct.nonempty_holomorph_mulEquiv_prod_of_complete hZ hinn
  exact Nat.card_congr e.toEquiv
