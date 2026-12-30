/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Galois.CompatiblePairs

/-!
# Two extremes for the intersection of two finite Galois extensions

For equal fields only the diagonal pairs lift. If the intersection is the base field every pair
lifts. No condition on the ambient field beyond being an extension is required.
-/

open IntermediateField

variable {F E : Type*} [Field F] [Field E] [Algebra F E] (A B : IntermediateField F E)
  [FiniteDimensional F A] [FiniteDimensional F B] [IsGalois F A] [IsGalois F B]

example (σ τ : Gal(A/F)) : (σ, τ) ∈ (restrictNormalHomSupProd A A).range ↔ σ = τ := by
  rw [(restrictNormalHomSupProd_range_iff A A).2.2.2.2.2]
  constructor
  · intro h
    exact AlgEquiv.ext fun x => Subtype.ext (h ⟨x, x.2, x.2⟩)
  · rintro rfl x
    rfl

example (h : A ⊓ B = ⊥) : Function.Bijective (restrictNormalHomSupProd A B) := by
  refine ⟨restrictNormalHomSupProd_injective A B, fun σ => ?_⟩
  apply ((restrictNormalHomSupProd_range_iff A B).2.2.2.2.2 σ).mpr
  rintro ⟨x, hx⟩
  have hx' : x ∈ (⊥ : IntermediateField F E) := h ▸ hx
  obtain ⟨y, rfl⟩ := mem_bot.mp hx'
  change (σ.1 (algebraMap F A y) : E) = (σ.2 (algebraMap F B y) : E)
  rw [σ.1.commutes, σ.2.commutes]
  rfl
