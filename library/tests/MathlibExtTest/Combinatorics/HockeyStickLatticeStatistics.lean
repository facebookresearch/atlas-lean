/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.HockeyStickLatticeStatistics

/-! # Tests for lattice sequences counted by the statistics ω and μ -/

open MetaMathlibExt

-- Past the last position the entry reads `0`.
example : latticeEntry (m := 0) (h := 1) ![0, 1] 2 = 0 := by decide

-- With no ascent among the steps before position `η`, `γ_η = -1` and `μ_η = η`.
example : latticeGamma (m := 2) (h := 1) ![0, 0, 0, 1] 2 = -1 ∧
    latticeMu (m := 2) (h := 1) ![0, 0, 0, 1] 2 = 2 := by
  decide

-- `r = 1`, `k = 1`, `n = 0` (`η = 2`): one sequence for `i = 0` and `C(2, 1) = 2` for `i = 1`.
example : ((latticeSequences 2 1).filter fun L =>
      (1 : ℤ) * latticeOmega L 2 ≤ latticeMu L 2 ∧ latticeOmega L 2 = 1 - 0).card = 1 ∧
    ((latticeSequences 2 1).filter fun L =>
      (1 : ℤ) * latticeOmega L 2 ≤ latticeMu L 2 ∧ latticeOmega L 2 = 1 - 1).card = 2 := by
  decide

-- `r = 1`, `k = 2`, `n = 0`, `i = 1` (`η = 3`): the condition on `μ` leaves 2 of the 3 sequences
-- with `ω = 1`.
example : ((latticeSequences 3 2).filter fun L =>
      (1 : ℤ) * latticeOmega L 3 ≤ latticeMu L 3 ∧ latticeOmega L 3 = 2 - 1).card = 2 ∧
    ((latticeSequences 3 2).filter fun L => latticeOmega L 3 = 2 - 1).card = 3 := by
  decide

-- The count at `r = 2`, `k = 2`, `n = 1`, `i = 1` (`η = 6`) is `C(4, 1) = 4`.
example : ((latticeSequences 6 2).filter fun L =>
      (2 : ℤ) * latticeOmega L 6 ≤ latticeMu L 6 ∧ latticeOmega L 6 = 2 - 1).card = 4 :=
  card_latticeSequences_mu_ge 2 2 1 1 (by decide)

-- `i ≤ k` is needed: for `r = k = 0`, `n = 1`, `i = 1` (`η = 2`), `ω = k - i` reads `ω = 0`, and
-- the only sequence of `𝓛(2, 0)` qualifies, while `C(2, 1) = 2`.
example : ((latticeSequences 2 0).filter fun L =>
      (0 : ℤ) * latticeOmega L 2 ≤ latticeMu L 2 ∧ latticeOmega L 2 = 0 - 1).card = 1 ∧
    ((0 + 1) * 1 + 1).choose 1 = 2 := by
  decide
