/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.RichPointsOfSpaceLines

open MathlibExt.Geometry.LinesInEuclideanThreeSpaceShared
open WantedExt.Geometry.RichPointsOfSpaceLinesWanted

example (L : Finset (AffineSubspace ℝ E3)) : richPointSet L 0 = Set.univ := by
  ext x
  simp [richPointSet]

example : (richPoints ∅ (by simp) 2 le_rfl).val = ∅ := by
  ext x
  simp [richPoints, richPointSet]

-- Two distinct lines through the point suffice, regardless of how many others pass through it.
example (L : Finset (AffineSubspace ℝ E3)) (hL : ∀ ℓ ∈ L, IsLine ℓ) (x : E3) :
    x ∈ (richPoints L hL 2 le_rfl).val ↔
      ∃ a b, (a ∈ L ∧ x ∈ a) ∧ (b ∈ L ∧ x ∈ b) ∧ a ≠ b := by
  classical
  rw [(richPoints L hL 2 le_rfl).property x]
  change 1 < (L.filter (fun ℓ => x ∈ ℓ)).card ↔ _
  simp only [Finset.one_lt_card_iff, Finset.mem_filter]
