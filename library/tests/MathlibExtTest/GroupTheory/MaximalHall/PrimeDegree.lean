/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MaximalHall.PrimeDegree

open MaximalHall MulAction

variable {G X : Type*} [Group G] [Finite G]

example (P : Sylow 5 G) (h : Nat.card G = 660) : Nat.card P = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact sylow_card_of_not_sq P (by rw [h]; decide) (by rw [h]; decide)

example (h : Nat.card G = 160) : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ := by
  obtain ⟨N, hn, hne, _⟩ := normal_two_of_card h
  exact ⟨N, hn, hne⟩

example [MulAction G X] [FaithfulSMul G X] [IsPretransitive G X]
    (hg : Nat.card G = 9999360) (hx : Nat.card X = 31)
    (hs : ∀ H : Subgroup G, H ≠ ⊤ → IsPretransitive H X → ∀ x : X,
      Nat.card (stabilizer H x) = 5) : IsSimpleGroup G := by
  refine (prime_degree_reduction hg hx ?_).1
  intro H ht tr x _
  rw [hs H ht tr x]
  decide
