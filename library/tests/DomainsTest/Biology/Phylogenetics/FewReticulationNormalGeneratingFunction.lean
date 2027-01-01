/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.FewReticulationNormalGeneratingFunction

/-! Check the three generating functions for `2 * z ^ 2 < 1` and the ordered core
multiplicities at one fork and at the maximum of five forks for three reticulations. -/

namespace DomainsTest.Biology.Phylogenetics.FewReticulationNormalGeneratingFunction

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts

open WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted

example (z : ℝ) (hz : 2 * z ^ 2 < 1) :
    (HasSum (fun n : ℕ => (vertexLabelledNormalCount 1 n : ℝ) * z ^ n / n.factorial)
      (z * ((2 - 3 * z ^ 2) - (2 - z ^ 2) * Real.sqrt (1 - 2 * z ^ 2)) /
        (1 - 2 * z ^ 2) ^ ((3 : ℝ) / 2))) ∧
    (HasSum (fun n : ℕ => (vertexLabelledNormalCount 2 n : ℝ) * z ^ n / n.factorial)
      (z * ((11 * (z ^ 2) ^ 4 - 66 * (z ^ 2) ^ 3 + 50 * (z ^ 2) ^ 2 - 8 * z ^ 2) -
          (-28 * (z ^ 2) ^ 3 + 42 * (z ^ 2) ^ 2 - 8 * z ^ 2) * Real.sqrt (1 - 2 * z ^ 2)) /
        (1 - 2 * z ^ 2) ^ ((7 : ℝ) / 2))) ∧
    HasSum (fun n : ℕ => (vertexLabelledNormalCount 3 n : ℝ) * z ^ n / n.factorial)
      (z * ((877 * (z ^ 2) ^ 6 - 3065 * (z ^ 2) ^ 5 + 2392 * (z ^ 2) ^ 4 - 628 * (z ^ 2) ^ 3 +
            64 * (z ^ 2) ^ 2) -
          (110 * (z ^ 2) ^ 6 - 1455 * (z ^ 2) ^ 5 + 1860 * (z ^ 2) ^ 4 - 564 * (z ^ 2) ^ 3 +
            64 * (z ^ 2) ^ 2) * Real.sqrt (1 - 2 * z ^ 2)) /
        (1 - 2 * z ^ 2) ^ ((11 : ℝ) / 2)) :=
  hasSum_normalGeneratingFunction z hz

open Domains.Biology.Phylogenetics.FewReticulation

example : NormalHistogram.count 1 1 = 2 := by
  rw [NormalHistogram.count_one, NormalCoreTable.table_one]
  rfl

example : NormalHistogram.count 2 1 = 32 := by
  rw [NormalHistogram.count_two, NormalCoreTable.table_two]
  rfl

example : NormalHistogram.count 3 5 = 30240 := by
  rw [NormalCombination.count_three, NormalCoreTable.table_three]
  rfl

end DomainsTest.Biology.Phylogenetics.FewReticulationNormalGeneratingFunction
