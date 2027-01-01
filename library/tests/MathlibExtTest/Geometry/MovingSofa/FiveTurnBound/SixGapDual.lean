/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MovingSofa.FiveTurnBound.SixGapDual
import Mathlib.Tactic.NormNum

/-! # Tests for the cuts and the six-gap estimate -/

namespace MovingSofa.FiveTurnBound

-- The second and third positions lie to the left of the first cut, and the
-- fourth position is beyond the right endpoint. Only two gaps have length.
example : ∃ x y : Fin 6 → ℝ, x 0 + y 0 = 3 ∧ x 1 + y 1 = 0 ∧ x 2 + y 2 = 0 ∧
    x 3 + y 3 = 1 ∧ x 4 + y 4 = 0 ∧ x 5 + y 5 = 0 ∧
    (∑ i, x i * ((rising i).2 - (rising i).1 * ∑ j, if i ≤ j then y j else 0)) +
    (∑ j, y j * ((falling j).2 - (falling j).1 * ∑ i, if i ≤ j then x i else 0)) ≤
      237 / 100 := by
  obtain ⟨c, x, y, h₀, h₆, _, hw, hxy, h⟩ :=
    six_gap_split 0 4 (by norm_num) ![3, 1, 1, 8, -1]
  have h₁ : c 1 = min 4 (max (c 0) 3) := hw 0
  have h₂ : c 2 = min 4 (max (c 1) 1) := hw 1
  have h₃ : c 3 = min 4 (max (c 2) 1) := hw 2
  have h₄ : c 4 = min 4 (max (c 3) 8) := hw 3
  have h₅ : c 5 = min 4 (max (c 4) (-1)) := hw 4
  change c 6 = 4 at h₆
  refine ⟨x, y, ?_, ?_, ?_, ?_, ?_, ?_, h⟩ <;>
    norm_num [(hxy _).2.2, h₆, h₅, h₄, h₃, h₂, h₁, h₀, min_def, max_def]

end MovingSofa.FiveTurnBound
