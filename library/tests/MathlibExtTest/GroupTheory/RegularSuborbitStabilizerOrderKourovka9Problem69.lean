/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.RegularSuborbitStabilizerOrderKourovka9Problem69

open MathlibExt.GroupTheory.RegularSuborbitStabilizerOrderKourovka9Problem69Wanted

example : ∃ (Ω : Type) (_ : Finite Ω) (G : Subgroup (Equiv.Perm Ω)),
    MulAction.IsPreprimitive G Ω ∧ ∃ α δ : Ω, δ ≠ α ∧
      (∀ g ∈ MulAction.stabilizer G α, ∀ h ∈ MulAction.stabilizer G α, g • δ = h • δ →
        ∀ ω ∈ MulAction.orbit (MulAction.stabilizer G α) δ, g • ω = h • ω) ∧
      Nat.card (MulAction.stabilizer G α) ≠
        Nat.card (MulAction.orbit (MulAction.stabilizer G α) δ) := by
  by_contra hn
  apply regularSuborbitStabilizerOrder_refuted
  intro Ω hΩ G hp α δ hd hr
  exact of_not_not fun he => hn ⟨Ω, hΩ, G, hp, α, δ, hd, hr, he⟩
