/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HigherANumbersPeriodicSumSumHigherANumberDeltaDifference

/-!
# Tests for the linear coefficient at `τ` and the `δ` sums between the cutoffs

Proposition 6 at `p = 5`, `d = 4`, where `τ⁻¹ = 2/3` has period `2`, and at `p = 3`, `d = 2`,
where `τ⁻¹ = 1/2` has period `1`. Corollary 5 at `p = 5`, `d = 4`, `r = 2`, and its form for every
natural number `r` at `r = 0`, which Corollary 5 excludes and where `γ = τ`.
-/

open Finset MetaMathlibExt

namespace MathlibExtTest.NumberTheory.HigherANumbersPeriodicSumSumHigherANumberDeltaDifference

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

-- Proposition 6 at `p = 5` and `d = 4`.
example :
    (∑ e ∈ Icc 1 (basePPeriod 5 (towerTau 5 4)⁻¹),
          deltaZeroSumCorrection 5 4 (towerTau 5 4)⁻¹ e) / basePPeriod 5 (towerTau 5 4)⁻¹ -
        basePDigitAverage 5 (towerTau 5 4)⁻¹ / (2 * ((5 : ℕ) : ℚ)) *
          (1 - 1 / (tauDen 5 4 : ℚ)) = 0 :=
  deltaZeroSumCorrection_average_towerTau 5 4 (by norm_num)

-- Proposition 6 at `p = 3` and `d = 2`, where `τ⁻¹ = 1/2` has period `1`.
example :
    (∑ e ∈ Icc 1 (basePPeriod 3 (towerTau 3 2)⁻¹),
          deltaZeroSumCorrection 3 2 (towerTau 3 2)⁻¹ e) / basePPeriod 3 (towerTau 3 2)⁻¹ -
        basePDigitAverage 3 (towerTau 3 2)⁻¹ / (2 * ((3 : ℕ) : ℚ)) *
          (1 - 1 / (tauDen 3 2 : ℚ)) = 0 :=
  deltaZeroSumCorrection_average_towerTau 3 2 (by norm_num)

-- Corollary 5 at `p = 5`, `d = 4` and `r = 2`.
example :
    ∃ C : ℕ → ℚ,
      (∀ n : ℕ, basePDelay 5 (towerGamma 5 4 2)⁻¹ ≤ n →
        C (n + Nat.lcm (basePPeriod 5 (towerTau 5 4)⁻¹) (basePPeriod 5 (towerGamma 5 4 2)⁻¹)) =
          C n) ∧
      ∀ n : ℕ, basePDelay 5 (towerGamma 5 4 2)⁻¹ ≤ n →
        ∑ i ∈ Ioc ⌊((5 : ℕ) : ℚ) ^ n / towerGamma 5 4 2⌋₊ ⌊((5 : ℕ) : ℚ) ^ n / towerTau 5 4⌋₊,
            (higherANumberDelta 5 4 i : ℚ) =
          1 / 2 * ((towerTau 5 4)⁻¹ - (towerGamma 5 4 2)⁻¹) * (1 - 1 / (tauDen 5 4 : ℚ)) *
              ((5 : ℕ) : ℚ) ^ n +
            (basePDigitAverage 5 (towerGamma 5 4 2)⁻¹ / (2 * ((5 : ℕ) : ℚ)) *
                (1 - 1 / (tauDen 5 4 : ℚ)) -
              (∑ e ∈ Ico (basePDelay 5 (towerGamma 5 4 2)⁻¹ + 1).toNat
                    ((basePDelay 5 (towerGamma 5 4 2)⁻¹ + 1).toNat +
                      basePPeriod 5 (towerGamma 5 4 2)⁻¹),
                  deltaZeroSumCorrection 5 4 (towerGamma 5 4 2)⁻¹ e) /
                basePPeriod 5 (towerGamma 5 4 2)⁻¹) * n +
            C n :=
  sum_higherANumberDelta_difference 5 4 (by norm_num) 2 (by norm_num)

-- At `r = 0` the two cutoffs coincide.
example : towerGamma 5 4 0 = towerTau 5 4 := by
  norm_num [towerGamma, towerTau]

-- The form for every natural number `r`, at `r = 0`.
example :
    ∃ C : ℕ → ℚ,
      (∀ n : ℕ, basePDelay 5 (towerGamma 5 4 0)⁻¹ ≤ n →
        C (n + Nat.lcm (basePPeriod 5 (towerTau 5 4)⁻¹) (basePPeriod 5 (towerGamma 5 4 0)⁻¹)) =
          C n) ∧
      ∀ n : ℕ, basePDelay 5 (towerGamma 5 4 0)⁻¹ ≤ n →
        ∑ i ∈ Ioc ⌊((5 : ℕ) : ℚ) ^ n / towerGamma 5 4 0⌋₊ ⌊((5 : ℕ) : ℚ) ^ n / towerTau 5 4⌋₊,
            (higherANumberDelta 5 4 i : ℚ) =
          1 / 2 * ((towerTau 5 4)⁻¹ - (towerGamma 5 4 0)⁻¹) * (1 - 1 / (tauDen 5 4 : ℚ)) *
              ((5 : ℕ) : ℚ) ^ n +
            (basePDigitAverage 5 (towerGamma 5 4 0)⁻¹ / (2 * ((5 : ℕ) : ℚ)) *
                (1 - 1 / (tauDen 5 4 : ℚ)) -
              (∑ e ∈ Ico (basePDelay 5 (towerGamma 5 4 0)⁻¹ + 1).toNat
                    ((basePDelay 5 (towerGamma 5 4 0)⁻¹ + 1).toNat +
                      basePPeriod 5 (towerGamma 5 4 0)⁻¹),
                  deltaZeroSumCorrection 5 4 (towerGamma 5 4 0)⁻¹ e) /
                basePPeriod 5 (towerGamma 5 4 0)⁻¹) * n +
            C n :=
  sum_higherANumberDelta_Ioc_towerGamma_towerTau 5 4 (by norm_num) 0

end MathlibExtTest.NumberTheory.HigherANumbersPeriodicSumSumHigherANumberDeltaDifference
