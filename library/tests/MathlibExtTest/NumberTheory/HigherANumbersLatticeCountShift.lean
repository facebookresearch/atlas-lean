/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HigherANumbersLatticeCountShift
import Mathlib.Tactic.NormNum

/-!
# Tests for shifting the lattice-count parameter

At `r₀ = 0` both cutoffs coincide, so the initial remainder vanishes for `λ = 0`.
The second test starts with a positive delay at the smallest prime.
-/

open MetaMathlibExt

example : ∃ N L : ℕ, 0 < L ∧ ∀ n ≥ N,
    higherANumberLatticeCount 5 4 6 (n + L) -
        1 / 2 * ((towerTau 5 4)⁻¹ - (towerGamma 5 4 6)⁻¹) * (5 : ℚ) ^ (2 * (n + L)) =
      higherANumberLatticeCount 5 4 6 n -
        1 / 2 * ((towerTau 5 4)⁻¹ - (towerGamma 5 4 6)⁻¹) * (5 : ℚ) ^ (2 * n) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hd : 4 ∣ 5 - 1 := by decide
  have h := (higherANumberLatticeCount_shift 5 4 hd 0).1 0
  simp only [zero_mul, sub_zero] at h
  apply h
  refine ⟨0, 1, by decide, fun n _ => ?_⟩
  rw [(higherANumberLatticeCount_eq_sums 5 4 hd 0 (n + 1)).2,
    (higherANumberLatticeCount_eq_sums 5 4 hd 0 n).2]
  simp [towerGamma, towerTau]

example : basePDelay 2 (towerGamma 2 1 5)⁻¹ = 3 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hg : towerGamma 2 1 1 = ((2 : ℕ) : ℚ) ^ 2 := by norm_num [towerGamma]
  rw [show 5 = (1 + 1) * 2 + 1 by decide,
    (higherANumberLatticeCount_shift 2 1 (by decide) 1).2, hg, basePDelay,
    padicValRat.inv, padicValRat.pow, padicValRat.self (by decide : 1 < 2)]
  norm_num
