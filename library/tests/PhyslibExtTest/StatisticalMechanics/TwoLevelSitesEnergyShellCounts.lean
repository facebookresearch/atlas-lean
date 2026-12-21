/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.StatisticalMechanics.TwoLevelSitesEnergyShellCounts

/-! Regression examples for the descending counting algorithm on three two-level sites. -/

open WantedExt.StatisticalMechanics

/-- For `N = 3` the successive rows are `(1)`, `(1, 1)`, `(1, 2, 1)` and `(1, 3, 3, 1)`. -/
example : List.ofFn (runCounts 3 1) = [1, 1, 0, 0] ∧ List.ofFn (runCounts 3 2) = [1, 2, 1, 0] ∧
    List.ofFn (runCounts 3 3) = [1, 3, 3, 1] := by
  decide

/-- Three sites with level spacing `1` have exactly three configurations of total energy `2`. -/
example : energyShellCard 3 1 2 = 3 := by
  have h := (twoLevelSites_energyShell_counts 3 1 one_pos).2.2.2.2.2.2 ⟨2, by omega⟩
  have hrun : runCounts 3 3 ⟨2, by omega⟩ = 3 := by decide
  rw [← h, hrun]
