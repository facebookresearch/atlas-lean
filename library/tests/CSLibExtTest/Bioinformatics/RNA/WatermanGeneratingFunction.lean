/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.RNA.WatermanGeneratingFunction
import Mathlib.Tactic.LinearCombination
meta import CSLibExt.Bioinformatics.RNA.PartitionFunction

/-! # Tests for the generating function of Waterman's numbers -/

namespace CSLibExtTest.Bioinformatics.RNA.WatermanGeneratingFunction

open PowerSeries Cslib.Bioinformatics.RNA.PartitionFunction

-- For the minimum hairpin size `2` the numbers start `1, 1, 1, 1, 2, 4, 8, 16, 33, 69`, so the
-- generating function from the index `2` on starts `x² + x³ + 2x⁴ + …`.
#guard (List.range 10).map (watermanNumber 2) = [1, 1, 1, 1, 2, 4, 8, 16, 33, 69]

/-- For `m = 0` the generating function of all of Waterman's numbers solves
`x² y² - (1 - x) y + 1 = 0`. -/
example {y : ℤ⟦X⟧} (hy : y = PowerSeries.mk fun n => (watermanNumber 0 n : ℤ)) :
    X ^ 2 * y ^ 2 - (1 - X) * y + 1 = 0 := by
  have h := watermanNumber_generatingFunction 0 (y := y) (by simp [hy])
  simpa using h

/-- For `m = 1` the generating function from the index `1` on solves
`x² y² - (1 - x - x²) y + x = 0`. -/
example {y : ℤ⟦X⟧}
    (hy : y = PowerSeries.mk fun n => if 1 ≤ n then (watermanNumber 1 n : ℤ) else 0) :
    X ^ 2 * y ^ 2 - (1 - X - X ^ 2) * y + X = 0 := by
  have h := watermanNumber_generatingFunction 1 hy
  rw [show Finset.Icc 1 (1 + 1) = {1, 2} by decide, Finset.sum_pair (by decide)] at h
  linear_combination h

end CSLibExtTest.Bioinformatics.RNA.WatermanGeneratingFunction
