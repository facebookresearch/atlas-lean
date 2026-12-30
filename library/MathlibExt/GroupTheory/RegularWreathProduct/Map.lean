/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.RegularWreathProduct

/-!
# Maps of regular wreath products

A homomorphism `D →* E` induces a homomorphism `D ≀ᵣ T →* E ≀ᵣ T` with the same acting group.
-/

@[expose] public section

namespace RegularWreathProduct

/-- Apply a homomorphism to each base coordinate and leave the acting component fixed. -/
def wreathMap (T : Type*) {D E : Type*} [Group T] [Group D] [Group E] (f : D →* E) :
    D ≀ᵣ T →* E ≀ᵣ T where
  toFun w := ⟨f ∘ w.left, w.right⟩
  map_one' := RegularWreathProduct.ext (funext fun _ ↦ map_one f) rfl
  map_mul' _ _ := RegularWreathProduct.ext (funext fun _ ↦ map_mul f _ _) rfl

end RegularWreathProduct
