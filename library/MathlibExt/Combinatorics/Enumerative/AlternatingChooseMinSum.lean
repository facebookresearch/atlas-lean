/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# An alternating binomial sum truncated by `min k d`

For `1 ≤ d` and `d + 1 ≤ n`,
`∑_{k=0}^{n} (-1)^(n-k) C(n, k) min(k, d) = (-1)^(n-d) C(n - 2, d - 1)`.

## Main declarations

* `Nat.sum_range_neg_one_pow_mul_choose_mul_min`
-/

@[expose] public section

open Finset Nat

namespace Nat

/-- For `1 ≤ d` and `d + 1 ≤ n`,
`∑ k ∈ range (n + 1), (-1)^(n - k) * C(n, k) * min k d = (-1)^(n - d) * C(n - 2, d - 1)`. -/
theorem sum_range_neg_one_pow_mul_choose_mul_min (d n : ℕ) (hd : 1 ≤ d) (hn : d + 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ (n - k) * ↑(n.choose k) * ↑(min k d)) =
    (-1 : ℤ) ^ (n - d) * ↑((n - 2).choose (d - 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hsign {k : ℕ} (hk : k ≤ n + 2) : (-1 : ℤ) ^ (n + 2 - k) = (-1) ^ n * (-1) ^ k := by
    rw [← pow_add, neg_one_pow_congr]
    grind
  -- Raising the truncation level from `e` to `e + 1` subtracts a partial alternating sum.
  have hstep {e : ℕ} (he : e ≤ n + 1) :
      ∑ k ∈ range (n + 3), (-1 : ℤ) ^ k * (n + 2).choose k * (min k (e + 1) : ℕ) =
        ∑ k ∈ range (n + 3), (-1 : ℤ) ^ k * (n + 2).choose k * (min k e : ℕ) -
          (-1) ^ e * (n + 1).choose e := by
    have h : ∑ k ∈ range (e + 1), (-1 : ℤ) ^ k * (n + 2).choose k = ∑ k ∈ range (n + 3),
        (-1 : ℤ) ^ k * (n + 2).choose k * ((min k e : ℕ) + 1 - (min k (e + 1) : ℕ)) :=
      sum_subset_zero_on_sdiff (by grind) (by grind) (by grind)
    simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_one,
      Int.alternating_sum_range_choose_eq_choose,
      Int.alternating_sum_range_choose_of_ne (n + 1).succ_ne_zero] at h
    linarith
  have key : ∑ k ∈ range (n + 3), (-1 : ℤ) ^ k * (n + 2).choose k * (min k (d + 1) : ℕ) =
      -((-1) ^ d * n.choose d) := by
    induction d with
    | zero => rw [hstep (by omega)]; simp
    | succ d ih =>
      rw [hstep (by omega), ih (by omega) (by omega), Nat.choose_succ_succ]
      push_cast
      ring
  calc
    _ = ∑ k ∈ range (n + 3),
        (-1 : ℤ) ^ n * ((-1) ^ k * (n + 2).choose k * (min k (d + 1) : ℕ)) :=
      sum_congr rfl fun k hk ↦ by rw [hsign (by grind)]; ring
    _ = _ := by
      rw [← mul_sum, hsign (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel]
      linear_combination (-1 : ℤ) ^ n * key

end Nat
