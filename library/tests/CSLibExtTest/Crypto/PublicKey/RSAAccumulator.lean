/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Crypto.PublicKey.RSAAccumulator
import Mathlib.Tactic

/-! # Tests for accumulators in a group of unknown order -/

namespace Cslib.Crypto.PublicKey.Accumulator

variable {G X : Type*} [Group G] [Finite G]

-- Adding an element `x ∉ S` to the accumulator of `S` gives the accumulator of `insert x S`.
example [DecidableEq X] (g : G) (H : X → ℕ) (hH : ∀ x, (H x).Prime) (S : Finset X) (x : X)
    (hx : x ∉ S) :
    add g H hH S (accumulate g H hH S) rfl x hx = accumulate g H hH (insert x S) := by
  rw [add, accumulate, accumulate, Finset.prod_insert hx, pow_mul']

-- A membership proof for an element of `S` passes the check against the accumulator of `S`.
example [DecidableEq X] (g : G) (H : X → ℕ) (hH : ∀ x, (H x).Prime) (S : Finset X) (x : X)
    (hx : x ∈ S) :
    VerifiesMembership H hH (accumulate g H hH S) (membershipProof g H hH S x hx) x := by
  rw [VerifiesMembership, membershipProof, accumulate, ← pow_mul, Finset.prod_erase_mul _ _ hx]

-- A non-membership proof for an element outside `S` passes the check against the accumulator
-- of `S`.
example (g : G) (H : X → ℕ) (hH : ∀ x, (H x).Prime) (S : Finset X) (x : X) (hx : x ∉ S)
    (γ δ : ℤ) (hγδ : γ * ∏ y ∈ S, (H y : ℤ) + δ * H x = 1) :
    VerifiesNonMembership g H hH (accumulate g H hH S) x
      (nonMembershipProof g H hH S x hx γ δ hγδ) := by
  rw [VerifiesNonMembership, nonMembershipProof, accumulate]
  dsimp only
  rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast (g ^ δ), ← zpow_mul, ← zpow_add]
  push_cast
  rw [show (∏ y ∈ S, (H y : ℤ)) * γ + δ * H x = 1 by linarith [hγδ], zpow_one]

-- The accumulator of the empty set is `g`.
example (g : G) (H : X → ℕ) (hH : ∀ x, (H x).Prime) : accumulate g H hH ∅ = g := by
  simp [accumulate]

end Cslib.Crypto.PublicKey.Accumulator
