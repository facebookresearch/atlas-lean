/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.WalkingToInfinityBinarySquarefreeWalkExpectationBounds
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.NumberTheory.WalkingToInfinityBinarySquarefreeWalkExpectationBounds

open MetaMathlibExt

example :
    (2314 : ℝ) / 1000 <
        ∑' k : ℕ, (rightTruncSquarefreeCount 2 (k + 1) : ℝ) / 2 ^ (k + 1) ∧
      ∑' k : ℕ, (rightTruncSquarefreeCount 2 (k + 1) : ℝ) / 2 ^ (k + 1) <
        (2315 : ℝ) / 1000 := by
  obtain ⟨hl, hu⟩ := binary_squarefree_walk_expectation_bounds
  exact ⟨lt_of_lt_of_le (by norm_num) hl, lt_of_le_of_lt hu (by norm_num)⟩

end MathlibExtTest.NumberTheory.WalkingToInfinityBinarySquarefreeWalkExpectationBounds
