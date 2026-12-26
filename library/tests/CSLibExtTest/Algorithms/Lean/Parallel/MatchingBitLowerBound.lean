/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Parallel.MatchingBitLowerBound

/-! # Matching counts and bit budgets -/

namespace Cslib.Algorithms.Lean.Parallel.MPC.Tests

example : Nat.card (Matching 0) = 1 := (matching_count 0).trans (by decide)

example : Nat.card (Matching 2) = 3 := (matching_count 2).trans (by decide)

example (G : Matching 2) : G.val.edgeSet.ncard = 2 := matching_edges G

example (enc : Matching 2 → Fin 1 → Bool) : ¬ Function.Injective enc := by
  intro h
  have hc := Nat.card_le_card_of_injective enc h
  rw [matching_count, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool] at hc
  exact absurd hc (by decide)

example (enc : Matching 4 → List Bool) (h : Function.Injective enc) :
    ∃ G, 0 < (enc G).length := by
  by_contra! hlen
  have := matching_list_bits (by decide) enc h hlen
  exact absurd this (by decide)

end Cslib.Algorithms.Lean.Parallel.MPC.Tests
