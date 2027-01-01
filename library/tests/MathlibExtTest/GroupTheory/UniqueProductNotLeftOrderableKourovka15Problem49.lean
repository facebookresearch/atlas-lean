/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.UniqueProductNotLeftOrderableKourovka15Problem49
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Data.ZMod.Basic

namespace MathlibExtTest.GroupTheory.UniqueProductNotLeftOrderableKourovka15Problem49

open MathlibExt.GroupTheory.UniqueProductNotLeftOrderableKourovka15Problem49Wanted

-- A group with unique products and no left order has a group ring over `ℤ` without zero divisors.
example : ∃ (G : Type) (_ : Group G),
    NoZeroDivisors (MonoidAlgebra ℤ G) ∧ ¬ IsLeftOrderable G := by
  obtain ⟨G, _, _, hG⟩ := uniqueProductGroupNotLeftOrderable_holds
  exact ⟨G, inferInstance, inferInstance, hG⟩

-- The theorem refutes the converse of this implication: a left order gives unique products.
private theorem uniqueProds_of_isLeftOrderable {G : Type*} [Group G] (h : IsLeftOrderable G) :
    UniqueProds G := by
  obtain ⟨r, hr⟩ := h
  let := r
  have : MulLeftStrictMono G := ⟨fun c a b hab ↦
    (hr a b c hab.le).lt_of_ne fun e ↦ hab.ne (mul_left_cancel e)⟩
  infer_instance

-- The condition on left orders is needed: the infinite cyclic group has unique products, but it is
-- left-orderable.
example : UniqueProds (Multiplicative ℤ) ∧ IsLeftOrderable (Multiplicative ℤ) :=
  ⟨inferInstance, inferInstance, fun _ _ c h ↦ mul_le_mul_right h c⟩

-- The condition on products is needed: the group of order two is not left-orderable, but it does
-- not have unique products.
example : ¬ IsLeftOrderable (Multiplicative (ZMod 2)) ∧
    ¬ UniqueProds (Multiplicative (ZMod 2)) := by
  have h : ¬ UniqueProds (Multiplicative (ZMod 2)) := by
    intro h
    obtain ⟨a, -, b, -, hab⟩ := h.uniqueMul_of_nonempty Finset.univ_nonempty Finset.univ_nonempty
    have key : ∀ a b : Multiplicative (ZMod 2),
        a * .ofAdd 1 * (.ofAdd 1 * b) = a * b ∧ a * .ofAdd 1 ≠ a := by decide
    exact (key a b).2 (hab (Finset.mem_univ _) (Finset.mem_univ _) (key a b).1).1
  exact ⟨fun h' ↦ h (uniqueProds_of_isLeftOrderable h'), h⟩

end MathlibExtTest.GroupTheory.UniqueProductNotLeftOrderableKourovka15Problem49
