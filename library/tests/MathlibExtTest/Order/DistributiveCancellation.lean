/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Order.DistributiveCancellation

/-!
# Tests for lattice cancellation

The natural numbers satisfy cancellation. Neither the diamond nor the pentagon does.
-/

public section

namespace MathlibExtTest.Order

open MathlibExt.Order MathlibExt.Order.ForbiddenSublattices

example (a x y : ℕ) (hi : a ⊓ x = a ⊓ y) (hs : a ⊔ x = a ⊔ y) : x = y :=
  (distributive_iff_cancellative ℕ).mp inf_sup_left a x y hi hs

example : ¬ ∀ z x y : M₃, z ⊓ x = z ⊓ y → z ⊔ x = z ⊔ y → x = y := by
  intro h
  have he := (distributive_iff_cancellative M₃).mpr h M₃.c M₃.a M₃.b
  exact (by decide : M₃.c ≠ M₃.bot) he

example : ¬ ∀ z x y : N₅, z ⊓ x = z ⊓ y → z ⊔ x = z ⊔ y → x = y := by
  intro h
  have he := (distributive_iff_cancellative N₅).mpr h N₅.b N₅.a N₅.c
  exact (by decide : N₅.b ≠ N₅.a) he

end MathlibExtTest.Order
