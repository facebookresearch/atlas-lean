/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CyclicPairDerived.PrimeAction

/-!
# Common fixed points at exponent three
-/

open MathlibExt.GroupTheory.CyclicPairDerived
open scoped commutatorElement IsMulCommutative

example {G : Type} [Group G] [Finite G] (h : PairPowers G)
    (H : Subgroup G) [H.Normal] [IsMulCommutative H] [Nontrivial H]
    (ha : ∀ a : Additive H, (3 : ℤ) • a = 0) :
    ∃ a : Additive H, a ≠ 0 ∧ ∀ x y : G, action H ⁅x, y⁆ a = a := by
  obtain ⟨a, he, hf⟩ := common_fixed H h Nat.prime_three ha
  exact ⟨a, he, fun x y ↦ hf _ ⟨x, y, rfl⟩⟩
