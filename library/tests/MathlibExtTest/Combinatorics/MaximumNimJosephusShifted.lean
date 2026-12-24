/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.MaximumNimJosephusShifted

/-! # Tests for the Josephus survivor formula from the orbit of `k - 1`

The formula bounds the survivor by the number of people. For `k = 3` and `n = 4` its step is the
third step of the orbit `2, 4, 7, 11` of `2` under `h_3`. For `n = 1` no step `p ≥ 1` meets the
crossing condition, which is why the formula assumes `n ≥ 2`.
-/

namespace MathlibExtTest.MaximumNimJosephusShifted

open MetaMathlibExt

/-- The formula gives `J_k(n) ≤ n`. -/
example (k n : ℕ) (hk : 2 ≤ k) (hn : 2 ≤ n) : josephus k n ≤ n := by
  obtain ⟨p, -, -, hreach, hsurvivor⟩ := josephus_eq_mul_sub_iterate_maximumNimH_pred k n hk hn
  have hsplit : n * (k - 1) + n = n * k := by
    rw [← Nat.mul_succ, show (k - 1).succ = k by omega]
  omega

/-- For `k = 3` and `n = 4` the orbit of `2` under `h_3` is `2, 4, 7, 11`, so it first reaches or
exceeds `4 · 2 = 8` at step `3`, and the survivor is `4 · 3 - 11 = 1`. -/
example : Nat.iterate (maximumNimH 3) 2 2 < 4 * 2 ∧ 4 * 2 ≤ Nat.iterate (maximumNimH 3) 3 2 ∧
    josephus 3 4 = 4 * 3 - Nat.iterate (maximumNimH 3) 3 2 := by
  decide

/-- For `n = 1` no step `p ≥ 1` has `h_k^{p-1}(k-1) < 1 · (k - 1)`: the orbit never drops below
its starting point `k - 1`. -/
example (k p : ℕ) : ¬ Nat.iterate (maximumNimH k) (p - 1) (k - 1) < 1 * (k - 1) := by
  have grows : ∀ j, k - 1 ≤ Nat.iterate (maximumNimH k) j (k - 1) := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', maximumNimH]
      exact ih.trans ((Nat.le_add_right _ _).trans (Nat.le_succ _))
  rw [Nat.one_mul]
  exact Nat.not_lt.mpr (grows (p - 1))

end MathlibExtTest.MaximumNimJosephusShifted
