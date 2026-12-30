/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EgyptianLeastStart.PrimeObstruction

/-!
# A prime start cannot work below its first proper multiple
-/

open MathlibExt.NumberTheory.EgyptianLeastStart

example {s : Finset ℕ} (h : 5 ∈ s) (hs : ∀ n ∈ s, 5 ≤ n ∧ n ≤ 9) :
    ∑ n ∈ s, (1 : ℚ) / n ≠ 1 := by
  intro he
  have hb := prime_obstruction (by decide : Nat.Prime 5) h hs he
  rw [show 9 / 5 = 1 from rfl] at hb
  simp [Nat.lcmUpto] at hb
