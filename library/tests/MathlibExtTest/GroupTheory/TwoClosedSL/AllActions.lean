/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TwoClosedSL.AllActions

open MathlibExt.GroupTheory.TwoClosedSL Matrix
open scoped MatrixGroups

-- The product test excludes an order-three shift even when only the class modulo `K` matters.
example {K : Subgroup (ZMod 13)ˣ} {a b c : (ZMod 13)ˣ} (ha : a ^ 3 ∈ K)
    (h : a ∉ K) (hab : a * b ∈ K) (hac : a * c ∈ K) : b * c ∉ K :=
  fun hbc => h (mem_of_cube_and_products ha hab hac hbc)

-- No finiteness, transitivity or faithfulness of individual orbits is assumed.
local notation "S" => SL(2, ZMod 13)

example {Ω : Type} [MulAction S Ω] [FaithfulSMul S Ω] (σ : Equiv.Perm Ω)
    (hp : ∀ a b, ∃ g : S, σ a = g • a ∧ σ b = g • b) : ∃! g : S, ∀ y, σ y = g • y := by
  obtain ⟨g, hg⟩ := faithful_action_agreement inferInstance hp
  exact ⟨g, hg, fun k hk => FaithfulSMul.eq_of_smul_eq_smul fun y => (hk y).symm.trans (hg y)⟩
