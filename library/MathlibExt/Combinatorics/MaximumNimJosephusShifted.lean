/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.MaximumNimJosephusZero

/-! # The Josephus survivor from the orbit of `k - 1` under the Maximum Nim map

For `k ≥ 2` and `n ≥ 2`, the Josephus survivor `josephus k n` is `n k - h_k^p(k - 1)`, where `p` is
the step at which the orbit of `k - 1` under the Maximum Nim map `h_k` first reaches or exceeds
`n (k - 1)` (`josephus_eq_mul_sub_iterate_maximumNimH_pred`).
-/

namespace MetaMathlibExt

/-- **Josephus survivor via the shifted iteration.** Let $k \ge 2$ and $n \ge 2$ be natural
numbers, let $h_k(x) = x + \lfloor x/(k-1) \rfloor + 1$ for natural numbers $x$, and write
$h_k^p$ for the $p$-th iterate of $h_k$. Then there is a natural number $p \ge 1$ with
$h_k^{p-1}(k-1) < n(k-1) \le h_k^p(k-1)$ and $J_k(n) = nk - h_k^p(k-1)$, where $J_k$ is the
Josephus function for elimination step $k$.

The hypothesis $n \ge 2$ is needed: for $n = 1$ every $p \ge 1$ has
$h_k^{p-1}(k-1) \ge k - 1 = n(k-1)$, so no such $p$ exists.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Corollary 1 (`integers-2024-G5-cor-1`). -/
public theorem josephus_eq_mul_sub_iterate_maximumNimH_pred (k n : ℕ)
    (hk : 2 ≤ k) (hn : 2 ≤ n) :
    ∃ p, 1 ≤ p ∧
      Nat.iterate (maximumNimH k) (p - 1) (k - 1) < n * (k - 1) ∧
      n * (k - 1) ≤ Nat.iterate (maximumNimH k) p (k - 1) ∧
      josephus k n = n * k - Nat.iterate (maximumNimH k) p (k - 1) := by
  -- Below `k - 1` the quotient in `h_k` vanishes, so the orbit of `0` counts up to `k - 1`.
  have counts : ∀ i ≤ k - 1, Nat.iterate (maximumNimH k) i 0 = i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega), maximumNimH,
        Nat.div_eq_of_lt (show i < k - 1 by omega)]
  have shifted (j : ℕ) :
      Nat.iterate (maximumNimH k) j (k - 1) = Nat.iterate (maximumNimH k) (j + (k - 1)) 0 := by
    rw [Function.iterate_add_apply, counts (k - 1) le_rfl]
  have orbit_mono : Monotone fun i => Nat.iterate (maximumNimH k) i 0 :=
    monotone_nat_of_le_succ fun i => by
      rw [Function.iterate_succ_apply', maximumNimH]
      exact (Nat.le_add_right _ _).trans (Nat.le_succ _)
  obtain ⟨q, -, hbelow, hreach, hsurvivor⟩ :=
    josephus_eq_mul_sub_iterate_maximumNimH_zero k n hk (by omega)
  -- The zero orbit reaches or exceeds `n (k - 1) ≥ 2 (k - 1)` only after step `k - 1`.
  have hq : k - 1 < q := by
    by_contra! hle
    have horbit : Nat.iterate (maximumNimH k) q 0 ≤ k - 1 := by
      simpa only [counts (k - 1) le_rfl] using orbit_mono hle
    have htwo : 2 * (k - 1) ≤ n * (k - 1) := Nat.mul_le_mul_right _ hn
    omega
  -- Shift the crossing step `q` of the orbit of `0` back by the `k - 1` steps that this orbit
  -- takes to reach `k - 1`.
  refine ⟨q - (k - 1), by omega, ?_, ?_, ?_⟩
  · rwa [shifted, show q - (k - 1) - 1 + (k - 1) = q - 1 by omega]
  · rwa [shifted, show q - (k - 1) + (k - 1) = q by omega]
  · rwa [shifted, show q - (k - 1) + (k - 1) = q by omega]

end MetaMathlibExt
