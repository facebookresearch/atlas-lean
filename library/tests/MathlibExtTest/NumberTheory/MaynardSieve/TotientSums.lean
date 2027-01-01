/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MaynardSieve.TotientSums
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the sums of `1/φ(u)` over squarefree `u` coprime to `W`
-/

namespace MathlibExtTest.NumberTheory.MaynardSieve.TotientSums

open MathlibExt.NumberTheory.MaynardSieve

example : sqfreeWeight 2 3 = 1 / 2 := by
  rw [sqfreeWeight, ite_eq_left ⟨Nat.prime_three.squarefree, by decide⟩,
    Nat.totient_prime Nat.prime_three]
  norm_num

-- The weight vanishes at `9`, which is not squarefree, and at `6`, which is not coprime to `2`.
example : sqfreeWeight 2 9 = 0 := by
  have h : ¬ Squarefree 9 := by decide +kernel
  simp [sqfreeWeight, h]

example : sqfreeWeight 2 6 = 0 := by
  have h : ¬ Nat.Coprime 6 2 := by decide
  simp [sqfreeWeight, h]

/-- For `W = 1`, the sum of `1/φ(u)` over squarefree `u ≤ M` is `log M + O(1)`. -/
example : ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M → |sqfreeTotientSum 1 M - Real.log M| ≤ C := by
  simpa using exists_abs_sqfreeTotientSum_sub_le (W := 1) one_pos

end MathlibExtTest.NumberTheory.MaynardSieve.TotientSums
