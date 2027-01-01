/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CountableAbelianCenterFinitelyPresentedKourovka5Problem47
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Consequences of the positive answer to Kourovka Problem 5.47
-/

open MathlibExt.GroupTheory.CountableAbelianCenterFinitelyPresentedKourovka5Problem47Wanted

-- The theorem with the proposition unfolded, for the additive group of the rationals.
example : ∃ (G : Type) (_ : Group G) (_ : Group.IsFinitelyPresented G)
    (f : Multiplicative ℚ →* G), Function.Injective f ∧ ∀ q, f q ∈ Subgroup.center G :=
  have : Countable (Multiplicative ℚ) := inferInstanceAs (Countable ℚ)
  countableAbelianEmbedsInCenter_holds (Multiplicative ℚ)

-- A free abelian group of countably infinite rank.
example : ∃ (G : Type) (_ : Group G) (_ : Group.IsFinitelyPresented G)
    (f : Multiplicative (ℕ →₀ ℤ) →* G), Function.Injective f ∧ ∀ x, f x ∈ Subgroup.center G :=
  have : Countable (Multiplicative (ℕ →₀ ℤ)) := inferInstanceAs (Countable (ℕ →₀ ℤ))
  countableAbelianEmbedsInCenter_holds (Multiplicative (ℕ →₀ ℤ))

-- Finite cyclic groups give central elements of every positive finite order.
example (n : ℕ) [NeZero n] : ∃ (G : Type) (_ : Group G) (_ : Group.IsFinitelyPresented G),
    ∃ z ∈ Subgroup.center G, orderOf z = n := by
  obtain ⟨G, _, hG, f, hf, hc⟩ :=
    countableAbelianEmbedsInCenter_holds (Multiplicative (ZMod n))
  exact ⟨G, _, hG, _, hc (.ofAdd 1),
    by rw [orderOf_injective f hf, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]⟩
