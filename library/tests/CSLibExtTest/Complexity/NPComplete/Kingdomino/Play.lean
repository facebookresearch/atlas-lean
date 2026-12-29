/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.Kingdomino.Play

open MetaMathlibExt.Complexity.NPComplete.Kingdomino

/-- A move with `((1, 1), (2, 0))` requires a pair of sites where the tile can be placed. -/
example (B C : List PlacedCell) (h : Move B ((1, 1), (2, 0)) C) :
    ∃ u v, CanPlace B ((1, 1), (2, 0)) u v := by
  cases h with
  | put hp => exact ⟨_, _, hp⟩
  | lose _ h₁ _ => exact absurd h₁ (by decide)

/-- At the empty sequence the inventory bound is attainable. -/
example : KingdominoFeasible ([], 0) :=
  (feasible_ceiling_iff (τ := []) (by simp [Tagged, stock])).mpr
    ⟨[], .nil, by simp [Joined]⟩
