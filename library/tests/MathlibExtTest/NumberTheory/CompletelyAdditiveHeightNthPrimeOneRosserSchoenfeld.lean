/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CompletelyAdditiveHeightNthPrimeOneRosserSchoenfeld

namespace MathlibExtTest.NumberTheory.CompletelyAdditiveHeightNthPrimeOneRosserSchoenfeld

open MetaMathlibExt

-- The bounds apply simultaneously to two successive indices above the threshold.
-- Subtracting the lower bound at the first index from the upper bound at the
-- second gives a bound on the gap.
example :
    ∃ k : ℕ, 6 ≤ k ∧
      (nthPrimeOne (k + 1) : ℝ) - nthPrimeOne k ≤
        ((k + 1 : ℕ) : ℝ) * (Real.log (k + 1 : ℕ) + Real.log (Real.log (k + 1 : ℕ))) -
          (k : ℝ) * (Real.log k + Real.log (Real.log k) - 1) := by
  obtain ⟨k₀, h⟩ := nthPrimeOne_rosser_schoenfeld
  let k := max 6 k₀
  have hk : k₀ ≤ k := le_max_right _ _
  exact ⟨k, le_max_left _ _, sub_le_sub (h (k + 1) (hk.trans (Nat.le_succ k))).2 (h k hk).1⟩

end MathlibExtTest.NumberTheory.CompletelyAdditiveHeightNthPrimeOneRosserSchoenfeld
