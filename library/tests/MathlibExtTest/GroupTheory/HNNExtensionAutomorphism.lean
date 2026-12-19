/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HNNExtensionAutomorphism

open HNNExtension

/-- Along the identity automorphism, the HNN extension is `G ⋊ ℤ` with the trivial action. -/
example {G : Type*} [Group G] :
    Nonempty (HNNExtension G ⊤ ⊤ (topMulEquivOfMulAut (1 : MulAut G)) ≃*
      G ⋊[zpowersHom (MulAut G) 1] Multiplicative ℤ) :=
  nonempty_mulEquiv_semidirectProduct_of_mulAut 1

/-- Hence the HNN extension along an automorphism maps onto `ℤ`. -/
example {G : Type*} [Group G] (φ : MulAut G) :
    ∃ f : HNNExtension G ⊤ ⊤ (topMulEquivOfMulAut φ) →* Multiplicative ℤ,
      Function.Surjective f := by
  obtain ⟨e⟩ := nonempty_mulEquiv_semidirectProduct_of_mulAut φ
  exact ⟨SemidirectProduct.rightHom.comp e.toMonoidHom,
    SemidirectProduct.rightHom_surjective.comp e.surjective⟩
