/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Homotopy.ProductLift
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective

/-!
# Products of K-injective complexes

Maps from an acyclic complex into each K-injective factor are homotopic to zero.
The product homotopy lift combines those homotopies and proves K-injectivity of
the product.
-/

@[expose] public noncomputable section

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasProducts.{w} C]
  {α : Type w} (K : α → CochainComplex C ℤ) [∀ a, (K a).IsKInjective]

/-- K-injectivity of a product vertex follows from its universal product fan
and the component homotopies of maps from acyclic complexes. -/
theorem isKInjective_of_productFan {P : CochainComplex C ℤ}
    (π : ∀ a, P ⟶ K a) (hp : IsLimit (Fan.mk P π)) : P.IsKInjective where
  nonempty_homotopy_zero f hA := ⟨Homotopy.intoProduct K π hp (fun a => by
    simpa only [Limits.zero_comp] using IsKInjective.homotopyZero (f ≫ π a) hA)⟩

/-- The product of K-injective complexes is K-injective. -/
instance product_isKInjective : (∏ᶜ K).IsKInjective :=
  isKInjective_of_productFan K (Pi.π K) (limit.isLimit (Discrete.functor K))

end CochainComplex
