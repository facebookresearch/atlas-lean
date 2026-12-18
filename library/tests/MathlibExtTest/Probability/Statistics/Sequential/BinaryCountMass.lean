/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.Sequential.BinaryCountMass
import Mathlib.Tactic

/-!
# Tests for sequential count masses

The fair-coin mass $q(s, f) = (1/2)^{s + f}$ is a sequential count mass. Its ratio to the
Bernoulli likelihood at $x = 1/3$ is evaluated, averaged over one step and bounded, and the ratio
at the endpoint $x = 0$ shows the division-by-zero convention.
-/

namespace MathlibExtTest.Probability.Statistics.BinaryCountMass

open MathlibExt.Probability.Statistics

/-- The fair-coin mass $q(s, f) = (1/2)^{s + f}$ of a binary sequence with $s$ ones and $f$
zeros. -/
noncomputable def fairMass (s f : ℕ) : ℝ := (1 / 2 : ℝ) ^ (s + f)

/-- The fair-coin mass satisfies the three conditions of `IsSequentialCountMass`. -/
theorem isSequentialCountMass_fairMass : IsSequentialCountMass fairMass where
  zero_zero := by simp [fairMass]
  pos s f := by
    unfold fairMass
    positivity
  succ_add s f := by
    unfold fairMass
    rw [show s + 1 + f = s + f + 1 by omega, show s + (f + 1) = s + f + 1 by omega, pow_succ]
    ring

-- `IsSequentialCountMass.le_one`: two ones and three zeros have mass at most one.
example : fairMass 2 3 ≤ 1 := isSequentialCountMass_fairMass.le_one 2 3

-- `countMassRatio` at the endpoint `x = 0`: the likelihood of one `1` is `0`, and the ratio is
-- `0` by the convention `a / 0 = 0`.
example : countMassRatio fairMass 0 1 0 = 0 := by
  simp [countMassRatio]

-- `countMassRatio` at `x = 1/3` for one `1` and one `0`: `(1/4) / (2/9) = 9/8`.
example : countMassRatio fairMass (1 / 3) 1 1 = 9 / 8 := by
  norm_num [countMassRatio, fairMass]

-- `countMassRatio_nonneg` at `x = 1/3`.
example : 0 ≤ countMassRatio fairMass (1 / 3) 1 1 :=
  countMassRatio_nonneg isSequentialCountMass_fairMass ⟨by norm_num, by norm_num⟩ 1 1

-- The two one-step ratios from the empty sequence at `x = 1/3`.
example : countMassRatio fairMass (1 / 3) 1 0 = 3 / 2 ∧
    countMassRatio fairMass (1 / 3) 0 1 = 3 / 4 := by
  norm_num [countMassRatio, fairMass]

-- `countMassRatio_step` at `x = 1/3`, `s = f = 0`: `(1/3) (3/2) + (2/3) (3/4) = 1`, the ratio of
-- the empty sequence.
example : (1 / 3 : ℝ) * countMassRatio fairMass (1 / 3) 1 0 +
    (1 - 1 / 3) * countMassRatio fairMass (1 / 3) 0 1 = 1 := by
  have h := countMassRatio_step isSequentialCountMass_fairMass (x := 1 / 3)
    ⟨by norm_num, by norm_num⟩ 0 0
  simp only [zero_add] at h
  rw [h]
  norm_num [countMassRatio, fairMass]

-- `countMassRatio_le` with `n = 2`: the ratio `27/32` of one `1` and two `0`s at `x = 1/3` is
-- at most `3^2 (3/2)^2 = 81/4`.
example : countMassRatio fairMass (1 / 3) 1 2 ≤ 81 / 4 :=
  calc countMassRatio fairMass (1 / 3) 1 2
      ≤ (1 / 3 : ℝ)⁻¹ ^ 2 * (1 - 1 / 3 : ℝ)⁻¹ ^ 2 :=
        countMassRatio_le isSequentialCountMass_fairMass ⟨by norm_num, by norm_num⟩
          (by norm_num) (by norm_num)
    _ = 81 / 4 := by norm_num

example : countMassRatio fairMass (1 / 3) 1 2 = 27 / 32 := by
  norm_num [countMassRatio, fairMass]

end MathlibExtTest.Probability.Statistics.BinaryCountMass
