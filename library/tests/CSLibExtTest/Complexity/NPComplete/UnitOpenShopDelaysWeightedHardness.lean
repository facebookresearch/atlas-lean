/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.UnitOpenShopDelaysWeightedHardness

/-! # Tests for the weighted open-shop reduction -/

open MetaMathlibExt.Complexity.NPComplete.UnitOpenShopDelaysWeighted

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec unitOpenShopDelaysWeightedDec :=
  satDec_polyManyOneRed_unitOpenShopDelaysWeighted

-- Repeated occurrences share a cycle, including across opposite-polarity clauses.
example : after [[(0, true), (1, true), (0, true)], [(0, false), (1, false), (1, false)]] 2 = 3 ∧
    after [[(0, true), (1, true), (0, true)], [(0, false), (1, false), (1, false)]] 3 = 0 := by
  decide

-- Three false literals collide, but the corresponding true starts are distinct.
example : let φ := [[(0, true), (0, true), (0, true)]]
    let endAt := fun i t => offset φ (a φ i) 0 + t
    endAt 0 (a φ 0) = endAt 1 (a φ 1) ∧ endAt 1 (a φ 1) = endAt 2 (a φ 2) ∧
      endAt 0 (b φ 0) < endAt 1 (b φ 1) ∧ endAt 1 (b φ 1) < endAt 2 (b φ 2) := by
  decide

example : transform (0, [[]]) = noShop := by decide

example : UnitOpenShopDelaysWeightedFeasible (shop []) := by
  rw [placement_iff]
  exact ⟨fun _ => false, by simp [Satisfies]⟩
