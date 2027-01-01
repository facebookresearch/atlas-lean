/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EgyptianLeastStart.CorrectionScale

/-!
# A dyadic multiple across an exact threshold and a two-term cost
-/

open MathlibExt.NumberTheory.EgyptianLeastStart

example : ∃ j : ℕ, 12 < 2 ^ j * 3 ∧ 2 ^ j * 3 ≤ 24 :=
  dyadic_multiple (by decide) (by decide)

example (t : ℕ) :
    (t : ℚ) * (∑ n ∈ ({1, 4} : Finset ℕ).image ((cutoff t 4 + 1) * ·), (1 : ℚ) / n)
      ≤ 1 / 1000000 := by
  apply correction_cost (Nat.lt_succ_self _)
  simp

example (t : ℕ) : (height t 1 : ℝ) ≤ 2000000 * t * 3 := by
  simpa using height_le t 1
