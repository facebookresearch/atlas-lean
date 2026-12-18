/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.CubicGraphOrders

/-! # Tests for cubic graphs of prescribed order -/

namespace MathlibExtTest.CubicGraphOrders

open SimpleGraph

-- The smallest member is K₄. The next has both wrap-around and opposite edges, but no loops
-- or distance-two edges. All these adjacency queries compute on the labelled graph itself.
example : antipodalCycle 0 = ⊤ := by
  ext u v
  decide +revert

example : (antipodalCycle 1).Adj 5 0 ∧ (antipodalCycle 1).Adj 4 1 ∧
    ¬ (antipodalCycle 1).Adj 0 2 ∧ ¬ (antipodalCycle 1).Adj 0 0 := by decide

example : (antipodalCycle 3).neighborFinset 9 = {4, 8, 0} := by
  rw [antipodalCycle_neighborFinset]
  decide

example : (antipodalCycle 3).edgeFinset.card = 15 := antipodalCycle_card_edgeFinset 3

example (k : ℕ) : (antipodalCycle k).Connected := (antipodalCycle_isHamiltonian k).connected

private abbrev CubicAt (n : ℕ) :=
  ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj, G.IsRegularOfDegree 3

example : CubicAt 0 ∧ ¬ CubicAt 1 ∧ ¬ CubicAt 2 ∧ ¬ CubicAt 3 ∧ CubicAt 4 ∧ ¬ CubicAt 5 := by
  simp only [CubicAt, exists_cubic_iff]
  decide

example {n : ℕ} (hn : Odd n) : ¬ CubicAt n := by
  rw [CubicAt, exists_cubic_iff]
  rintro (rfl | ⟨_, he⟩)
  · exact (by decide : ¬ Odd 0) hn
  · exact (Nat.not_even_iff_odd.mpr hn) he

end MathlibExtTest.CubicGraphOrders
