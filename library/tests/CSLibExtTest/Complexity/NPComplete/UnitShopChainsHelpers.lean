/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Relation

/-!
# Shared chain-acyclicity helper for unit-shop scheduling tests
-/

@[expose] public section

namespace CSLibExtTest.Complexity.NPComplete.UnitShopChainsHelpers

-- Arcs whose endpoints strictly increase admit no directed cycle.
theorem acyclic_of_increasing (chains : List (Nat × Nat)) (h : ∀ a ∈ chains, a.1 < a.2)
    (i : Nat) : ¬ Relation.TransGen (fun u v => (u, v) ∈ chains) i i := by
  intro hc
  have hlt : ∀ {a b}, Relation.TransGen (fun u v => (u, v) ∈ chains) a b → a < b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact Nat.lt_trans ih (h _ hbc)
  exact Nat.lt_irrefl i (hlt hc)

end CSLibExtTest.Complexity.NPComplete.UnitShopChainsHelpers
