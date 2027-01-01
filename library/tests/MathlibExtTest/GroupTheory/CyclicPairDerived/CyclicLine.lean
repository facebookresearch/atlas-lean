/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CyclicPairDerived.CyclicLine

/-!
# Simultaneous scalars on a conjugation orbit
-/

open MathlibExt.GroupTheory.CyclicPairDerived
open scoped IsMulCommutative

example {G : Type} [Group G] [Finite G] (h : PairPowers G)
    (H : Subgroup G) [H.Normal] [IsMulCommutative H] [Nontrivial H]
    (ha : ∀ a : Additive H, (2 : ℤ) • a = 0) :
    ∃ x : H, x ≠ 1 ∧ ∀ g : G, ∃ k : ℤ, g * x.val * g⁻¹ = x.val ^ k := by
  obtain ⟨a, he, hs⟩ := Quadratic.common_scalar (action_scalar h H)
    (common_fixed H h Nat.prime_two ha)
  refine ⟨a.toMul, he, fun g ↦ ?_⟩
  obtain ⟨k, hk⟩ := hs g
  exact ⟨k, congrArg (fun b : Additive H ↦ b.toMul.val) hk⟩
