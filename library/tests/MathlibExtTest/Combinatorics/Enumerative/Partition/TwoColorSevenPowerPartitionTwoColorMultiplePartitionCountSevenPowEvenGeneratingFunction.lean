/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.TwoColorSevenPowerPartitionTwoColorMultiplePartitionCountSevenPowEvenGeneratingFunction
import all MathlibExt.Combinatorics.Enumerative.Partition.TwoColorSevenPowerPartitionTwoColorMultiplePartitionCountSevenPowOddGeneratingFunction

/-!
# The two progressions for second-color parts divisible by 49

At `k = 1` and `β = 0` the progressions are `7n + 5` and `49n + 47`.
Their constant terms are the ordinary partition counts at five and forty-seven.
-/

open MetaMathlibExt Finset PowerSeries
open scoped PowerSeries.WithPiTopology

local notation "f₁" => euler ℚ 1
local notation "f₇" => euler ℚ 7

example :
    (PowerSeries.mk (fun n => (twoColorMultiplePartitionCount 49 (7 * n + 5) : ℚ)) =
      ∑ i ∈ Icc 1 49, (garvanYEven 1 1 i : ℚ⟦X⟧) *
        (X ^ (i - 1) * f₇ ^ (4 * i - 2) * (f₁ ^ (4 * i))⁻¹)) ∧
    (PowerSeries.mk (fun n => (twoColorMultiplePartitionCount 49 (49 * n + 47) : ℚ)) =
      ∑ j ∈ Icc 1 343, (garvanYEven 1 2 j : ℚ⟦X⟧) *
        (X ^ (j - 1) * f₇ ^ (4 * j) * (f₁ ^ (4 * j + 2))⁻¹)) :=
  twoColorMultiplePartitionCount_seven_pow_even_generatingFunction 1 0 (by decide)

example : twoColorMultiplePartitionCount 49 5 = 7 ∧
    twoColorMultiplePartitionCount 49 47 = 124754 := by
  obtain ⟨firstRow, secondRow⟩ := twoColorMultiplePartitionCount_seven_pow_even_generatingFunction
    1 0 (by decide)
  have constantSum (N : ℕ) (hN : 1 ≤ N) (v : ℕ → ℕ) :
      ∑ i ∈ Icc 1 N, (v i : ℚ) * 0 ^ (i - 1) = v 1 := by
    rw [sum_eq_single 1]
    · simp
    · intro i hi hn
      have hi₁ := (mem_Icc.mp hi).1
      simp [zero_pow (show i - 1 ≠ 0 by omega)]
    · exact fun hn => False.elim (hn (mem_Icc.mpr ⟨le_rfl, hN⟩))
  have cf := congrArg (constantCoeff (R := ℚ)) firstRow
  have cs := congrArg (constantCoeff (R := ℚ)) secondRow
  change constantCoeff (PowerSeries.mk _) = constantCoeff (∑ i ∈ Icc 1 49,
    (garvanYEven 1 1 i : ℚ⟦X⟧) * (X ^ (i - 1) * f₇ ^ (4 * i - 2) * (f₁ ^ (4 * i))⁻¹)) at cf
  change constantCoeff (PowerSeries.mk _) = constantCoeff (∑ i ∈ Icc 1 343,
    (garvanYEven 1 2 i : ℚ⟦X⟧) * (X ^ (i - 1) * f₇ ^ (4 * i) * (f₁ ^ (4 * i + 2))⁻¹)) at cs
  simp only [constantCoeff_mk, map_sum, map_mul, map_natCast, map_pow, constantCoeff_X,
    constantCoeff_inv, euler_const 7 (by decide), euler_const 1 one_ne_zero, one_pow, inv_one,
    mul_one] at cf cs
  rw [constantSum 49 (by decide)] at cf
  rw [constantSum 343 (by decide)] at cs
  have a : garvanYEven 1 1 1 = 7 := by decide
  have b : garvanYEven 1 2 1 = 124754 := by decide
  rw [a] at cf
  rw [b] at cs
  exact ⟨Nat.cast_injective (R := ℚ) cf, Nat.cast_injective (R := ℚ) cs⟩
