/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GleefulNumbersGleefulRepCountLe
import Mathlib.Tactic.NormNum

/-! # A cubic instance of the bound for counting gleeful representations -/

namespace MathlibExtTest.NumberTheory.GleefulNumbersGleefulRepCountLe

open Real

example :
    let A := log ((7 : ℝ) / 2) / log 7
    let B := log 8 / log 7 + log (log ((8 : ℝ) ^ (2 : ℕ))) / log 7 * (3 / 4)
    let C := ((7 : ℝ) / 6) ^ (1 / 4 : ℝ) * B ^ (3 / 4 : ℝ)
    let F := ((8 : ℝ) / 7) ^ (2 / 3 : ℝ) * (4 : ℝ) ^ (1 / 6 : ℝ) *
      C ^ (2 / 3 : ℝ) * (1 + 1 / (4 * A - 1))
    ({q : ℕ × ℕ | 0 < q.2 ∧
        ∑ i ∈ Finset.range q.2, Nat.nth Nat.Prime (q.1 + i) ^ (3 : ℕ) ≤ 10000}.ncard : ℝ) ≤
      (9 / 2 * (4 : ℝ) ^ (2 / 3 : ℝ)) *
        ((10000 : ℝ) ^ (1 / 2 : ℝ) / log 10000 ^ (3 / 2 : ℝ)) * (1.25506 * F) := by
  have hp₅ : Nat.nth Nat.Prime 5 = 13 := Nat.nth_count (by decide : Nat.Prime 13)
  have hp₆ : Nat.nth Nat.Prime 6 = 17 := Nat.nth_count (by decide : Nat.Prime 17)
  have hx : ∑ i ∈ Finset.range 7, Nat.nth Nat.Prime i ^ (3 : ℕ) ≤ 10000 := by
    norm_num [Finset.sum_range_succ, hp₅, hp₆]
  have h := MetaMathlibExt.gleefulRepCount_le 3 7 10000 (by decide) (by decide) hx
  norm_num at h ⊢
  exact h

end MathlibExtTest.NumberTheory.GleefulNumbersGleefulRepCountLe
