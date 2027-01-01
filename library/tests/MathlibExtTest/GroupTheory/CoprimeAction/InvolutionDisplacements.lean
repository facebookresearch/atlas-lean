/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CoprimeAction.InvolutionDisplacements

/-! # Tests for coprime automorphisms fixing an involution centralizer -/

open MathlibExt.GroupTheory.CoprimeAction

-- The identity automorphism of the group of order two, with `r = 3`, fixes the centralizer of
-- the involution, and its displacements lie in a normal subgroup of odd order.
example : ∃ N : Subgroup (Multiplicative (ZMod 2)), N.Normal ∧ Odd (Nat.card N) ∧
    ∀ x, x⁻¹ * (1 : MulAut (Multiplicative (ZMod 2))) x ∈ N := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine exists_odd_normal_of_fixes_centralizer (r := 3) (one_pow 3) ?_
    (t := Multiplicative.ofAdd 1) ?_ (fun y _ => rfl)
  · rw [Nat.card_eq_fintype_card]
    decide
  · rw [orderOf_eq_prime_iff]
    exact ⟨by decide, by decide⟩

-- On a finite simple group, such an automorphism is the identity.
example {X : Type} [Group X] [Finite X] [IsSimpleGroup X] {σ : MulAut X}
    (co : Nat.Coprime (orderOf σ) (Nat.card X)) {x : X} (hx : orderOf x = 2)
    (hc : ∀ y ∈ Subgroup.centralizer {x}, σ y = y) : σ = 1 :=
  eq_one_of_fixes_centralizer co hx hc
