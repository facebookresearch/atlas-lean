/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TotallyTwoClosedInsolubleKourovka20Problem1

open MathlibExt.GroupTheory.TotallyTwoClosedInsolubleKourovka20Problem1Wanted

-- Unfold all three definitions, including the quantifier over arbitrary faithful actions.
example : ∃ (G : Type) (_ : Group G), Finite G ∧ ¬Group.IsSolvable G ∧
    (∀ (Ω : Type) [MulAction G Ω], FaithfulSMul G Ω → ∀ σ : Equiv.Perm Ω,
      (∀ α β : Ω, ∃ g : G, σ α = g • α ∧ σ β = g • β) → ∃ g : G, ∀ ω : Ω, σ ω = g • ω) ∧
    ∃ N : Subgroup G, N.Normal ∧ Group.IsNilpotent N ∧ N ≠ ⊥ :=
  insolubleTotallyTwoClosedWithNontrivialFitting_holds
