/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.FixedInertia.FixedLoops

namespace FreeGroup.FixedInertia.Tests

-- For an involution the extension preserves any prescribed value on a fixed word.
example (A : Twist Bool (FreeGroup Bool) 2)
    (h : ∀ x, (∀ i, A.rotation 1 i ≠ i → A.d 1 x i = 0) → A.d 1 x = 0)
    (χ : MonoidHom.eqLocus A.aut.toMonoidHom (MonoidHom.id _) → ZMod 2)
    (hc : ∀ x y, χ (x * y) = χ x + χ y)
    (x : MonoidHom.eqLocus A.aut.toMonoidHom (MonoidHom.id _)) (hx : χ x = 1) :
    ∃ f : FreeGroup Bool → ZMod 2, (∀ u v, f (u * v) = f u + f v) ∧ f x = 1 := by
  obtain ⟨f, hf, he⟩ := A.extend_character h χ hc
  exact ⟨f, hf, (he x).trans hx⟩

end FreeGroup.FixedInertia.Tests
