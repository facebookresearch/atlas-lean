/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SparseAgreementResolution
import Mathlib.Tactic

/-!
# Resolve countable atom inventories from sparse noisy agreement orders

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22.
-/

namespace SparseAgreementResolutionTest

-- Both laws have one atom of mass 1/2. The first splits its remaining mass into two
-- quarters, the other into four eighths. The boundary atoms differ, yet every
-- discrepancy stays within the quarter-resolution envelope.
example (n : ℕ) :
    |((1/2 : ℝ)^(n+1) + 2*(1/4)^(n+1)) - ((1/2)^(n+1) + 4*(1/8)^(n+1))| ≤ (1/4)^n := by
  rw [abs_le]; constructor
  · have z := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num : (1/8:ℝ) ≤ 1/4) n
    rw [pow_succ (1/8 : ℝ)]; nlinarith only [z, pow_nonneg (by norm_num : (0:ℝ) ≤ 1/4) (n+1),
      pow_nonneg (by norm_num : (0:ℝ) ≤ 1/4) n]
  · rw [pow_succ (1/4 : ℝ)]; nlinarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/8) (n+1),
      pow_nonneg (by norm_num : (0:ℝ) ≤ 1/4) n]

example : ((1/2 : ℚ)^2 + 2*(1/4)^2) - ((1/2)^2 + 4*(1/8)^2) = 1/16 := by norm_num

end SparseAgreementResolutionTest
