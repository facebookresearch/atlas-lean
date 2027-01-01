/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EgyptianLeastStart.SmallTargets
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.NormNum

/-!
# The upper endpoint at an arbitrary sufficiently large start
-/

open MathlibExt.NumberTheory.EgyptianLeastStart

example {t : ℕ} (ht : 10000 ≤ t) :
    ∃ s : Finset ℕ, (∀ n ∈ s, t < n) ∧ ∑ n ∈ s, (1 : ℚ) / n = 1 / 1000 := by
  let M := modulus (height t (100 * t + 1)) (100 * t)
  have hd : 1000 ∣ M := (dvd_lcmUpto (by decide : 0 < 1000) (by omega : 1000 ≤ 100 * t)).trans
    (Nat.dvd_lcm_right _ _)
  have hR : ∃ z : ℤ, (M : ℚ) * (1 / 1000) = z := by
    refine ⟨↑(M / 1000), ?_⟩
    rw [Int.cast_natCast, Nat.cast_div_charZero hd, mul_one_div]
    norm_num
  obtain ⟨s, hs, he⟩ := small_targets ht (adequate_initial _) (by norm_num) le_rfl hR
  exact ⟨s, fun n hn => (hs n hn).1, he⟩
