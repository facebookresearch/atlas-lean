/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.TwoColorSevenPowerPartitionTwoColorMultiplePartitionCountSevenPowOddGeneratingFunction

/-!
# Progressions for second-color parts divisible by seven and by 343
-/

open MetaMathlibExt PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace TwoColorSevenPowerPartitionTwoColorMultiplePartitionCountSevenPowOddGeneratingFunction

private noncomputable def f (k : ℕ) : ℚ⟦X⟧ := ∏' n : ℕ, (1 - X ^ (k * (n + 1)))

example :
    PowerSeries.mk (fun n => (twoColorMultiplePartitionCount 7 (7 * n + 5) : ℚ)) =
      7 * (f 7 ^ 3 * (f 1 ^ 5)⁻¹) + 49 * (X * f 7 ^ 7 * (f 1 ^ 9)⁻¹) := by
  trans ∑ i ∈ Finset.Icc 1 7, (garvanYOdd 1 1 i : ℚ⟦X⟧) *
    (X ^ (i - 1) * f 7 ^ (4 * i - 1) * (f 1 ^ (4 * i + 1))⁻¹)
  · exact twoColorMultiplePartitionCount_seven_pow_odd_generatingFunction 1 0 (by decide)
  rw [show Finset.Icc 1 7 = ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) by decide]
  norm_num [garvanYOdd_one, garvanX]

example :
    (twoColorMultiplePartitionCount 343 4016 : ℚ) =
      coeff 1 (∑ i ∈ Finset.Icc 1 2401, (garvanYOdd 2 2 i : ℚ⟦X⟧) *
        (X ^ (i - 1) * f 7 ^ (4 * i - 1) * (f 1 ^ (4 * i + 1))⁻¹)) := by
  have h := congrArg (coeff (R := ℚ) 1)
    (twoColorMultiplePartitionCount_seven_pow_odd_generatingFunction 2 1 (by decide))
  rw [coeff_mk] at h
  exact h

end TwoColorSevenPowerPartitionTwoColorMultiplePartitionCountSevenPowOddGeneratingFunction
end MathlibExtTest.Combinatorics.Enumerative.Partition
