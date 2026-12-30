/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Snapping

open MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree Finset

-- The bound uses the distinct terminals, even with repeated input records.
example {i : RectilinearSteinerTreeInstance} (ne : (points i).Nonempty)
    (h : RectilinearSteinerTreeFeasible i) :
    ∃ V : Finset (ℤ × ℤ), points i ⊆ V ∧ V.card ≤ (points i).card ^ 2 ∧
      ∃ T : SimpleGraph V, T.IsTree ∧ totalWeight T ≤ i.2 := by
  obtain ⟨V, incl, grid, T, ht, hw⟩ := compressed ne h
  refine ⟨V, incl, (card_le_card grid).trans ?_, T, ht, hw⟩
  rw [card_product, pow_two]
  exact Nat.mul_le_mul card_image_le card_image_le
