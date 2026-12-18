/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HigherANumbersPeriodicSumHigherANumberLatticeCountREqSucc

/-!
# Tests for the lattice-point count for `r = p + 1`

At `p = 5`, `d = 4` (so `τ = 3/2` and `γ = 15/2`) the count at `n = 1` is `6`, and at `p = 3`,
`d = 2` (so `τ = 2` and `γ = 6`) the count at `n = 2` is `13`. At `p = 5`, `d = 4`, `n = 0` the
count is `0` while the formula gives `-2/5`, so the hypothesis `n ≥ 1` is needed.
-/

open MetaMathlibExt

namespace MathlibExtTest.NumberTheory.HigherANumbersPeriodicSumHigherANumberLatticeCountREqSucc

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

-- `p = 5`, `d = 4`, `n = 1`: `(1/2)(2/3 - 2/15) 5 ^ 2 + (1/2) 4 (2/3 - 1) = 6`.
example : higherANumberLatticeCount 5 4 (5 + 1) 1 = 6 := by
  rw [higherANumberLatticeCount_r_eq_succ 5 4 (by norm_num) 1 le_rfl]
  norm_num [towerTau, towerGamma]

-- `p = 3`, `d = 2`, `n = 2`: `(1/2)(1/2 - 1/6) 3 ^ 4 + (1/2) 2 (1/2 - 1) = 13`.
example : higherANumberLatticeCount 3 2 (3 + 1) 2 = 13 := by
  rw [higherANumberLatticeCount_r_eq_succ 3 2 (by norm_num) 2 (by norm_num)]
  norm_num [towerTau, towerGamma]

-- At `n = 0` the formula fails: the count is `0`, the formula's value is `-2/5`.
example : higherANumberLatticeCount 5 4 (5 + 1) 0 = 0 ∧
    1 / 2 * ((towerTau 5 4)⁻¹ - (towerGamma 5 4 (5 + 1))⁻¹) * ((5 : ℕ) : ℚ) ^ (2 * 0) +
      1 / 2 * (((5 : ℕ) : ℚ) - 1) * ((towerTau 5 4)⁻¹ - 1) = -2 / 5 := by
  constructor
  · have hγ : (towerGamma 5 4 6)⁻¹ < 1 := by norm_num [towerGamma]
    simp [higherANumberLatticeCount, hγ]
  · norm_num [towerTau, towerGamma]

end MathlibExtTest.NumberTheory.HigherANumbersPeriodicSumHigherANumberLatticeCountREqSucc
