/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.PoleFamilies

/-!
# The first eta powers and the second block at eleven
-/

open MathlibExt.PartitionCongruences PowerSeries

example (S : Subring ℂ) : Pivot S 2 (powers 5 6 2) := ((family_five S).basis 2 (by decide)).pivot

example (S : Subring ℂ) : Pivot S 7 (powers 7 4 7) := ((family_seven S).basis 7 (by decide)).pivot

example (x y : ℂ⟦X⟧) :
    Eleven.series x y 11 = Eleven.sixthSeries * (X ^ 5 * etaUnit 11 ^ 12) := by
  simp [Eleven.series, Eleven.blocks]
