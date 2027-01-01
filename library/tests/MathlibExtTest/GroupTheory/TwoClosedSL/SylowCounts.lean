/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TwoClosedSL.PrimeLabels
import MathlibExt.GroupTheory.TwoClosedSL.SylowCounts

open MathlibExt.GroupTheory.TwoClosedSL Matrix MulAction Subgroup
open scoped MatrixGroups

local notation "S" => SL(2, ZMod 13)

-- The conjugate count at seven meets the common-label hypothesis without a transitivity
-- hypothesis on the entire action.
example {Ω : Type} [MulAction S Ω] {x : Ω} (h : Nat.card (stabilizer S x) = 7)
    {σ : Ω → Ω} (hx : σ x = x) (hs : ∀ a b, ∃ g : S, σ a = g • a ∧ σ b = g • b) :
    ∃ u ∈ stabilizer S x, ∀ y ∈ orbit S x, σ y = u • y :=
  exists_common_label hx hs Nat.prime_seven h (many_stabilizers h (.inr rfl))

-- A proper subgroup cannot have both seven and thirteen as prime divisors.
example {H : Subgroup S} (h7 : 7 ∣ Nat.card H) (h13 : 13 ∣ Nat.card H) : H = ⊤ := by
  by_contra ht
  exact (show ¬7 ∣ 156 by decide) (h7.trans (card_dvd_borel ht h13))
