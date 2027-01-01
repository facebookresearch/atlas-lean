/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Chung's lemma: the `1/n` rate of a perturbed contraction

For `c > 1` and `d ≥ 0`, a real sequence with `u (n + 1) ≤ (1 - c / n) * u n + d / n ^ 2` for
all `n ≥ n₀`, where `n₀ ≥ c`, satisfies `u n ≤ K / n` for all `n ≥ n₀`, with
`K = max (n₀ * u n₀) (d / (c - 1))` (`MetaMathlibExt.le_div_of_chung_recursion`). This is the
step behind the `O(1/n)` rates of stochastic approximation with step sizes `c / n`; main's
`MetaMathlibExt.tendsto_zero_of_averaging` gives convergence without a rate for the equality form
of this recursion.

## Implementation notes

The proof is an induction from `n₀`. If `u n ≤ K / n`, then `1 - c / n ≥ 0` gives
`u (n + 1) ≤ (K (n - c) + d) / n ^ 2`, which is at most `K / (n + 1)` because
`n (d - K (c - 1)) + (d - K c) ≤ 0`: both brackets are nonpositive since `K ≥ d / (c - 1)` and
`K ≥ 0`.

## References

* K. L. Chung, *On a Stochastic Approximation Method*, The Annals of Mathematical Statistics,
  1954 (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt

/-- **Chung's lemma: the $1/n$ rate.** Let $c > 1$ and $d \ge 0$ be real numbers, let $n_0$ be a
natural number with $n_0 \ge c$ (so $n_0 \ge 2$), and let $(u_n)$ be a real sequence with
$$u_{n+1} \le \Bigl(1 - \frac{c}{n}\Bigr) u_n + \frac{d}{n^2} \quad \text{for all } n \ge n_0.$$
Then, with $K = \max\bigl(n_0 u_{n_0},\ d / (c - 1)\bigr)$, which is nonnegative,
$u_n \le K / n$ for all $n \ge n_0$.

Source: derived here. Background: K. L. Chung, *On a Stochastic Approximation Method*, The Annals
of Mathematical Statistics, 1954 (not read; unverified). -/
theorem le_div_of_chung_recursion {c d : ℝ} (hc : 1 < c) (hd : 0 ≤ d) {n₀ : ℕ} (hn₀ : c ≤ n₀)
    {u : ℕ → ℝ} (hu : ∀ n ≥ n₀, u (n + 1) ≤ (1 - c / n) * u n + d / n ^ 2) :
    ∀ n ≥ n₀, u n ≤ max (n₀ * u n₀) (d / (c - 1)) / n := by
  set K := max (n₀ * u n₀) (d / (c - 1)) with hK_def
  have hc1 : 0 < c - 1 := by linarith
  have hKd : d ≤ K * (c - 1) := (div_le_iff₀ hc1).1 (le_max_right _ _)
  have hK0 : 0 ≤ K := (div_nonneg hd hc1.le).trans (le_max_right _ _)
  have hn₀pos : (0 : ℝ) < n₀ := by linarith
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [le_div_iff₀ hn₀pos, mul_comm]
    exact le_max_left _ _
  | succ n hn ih =>
    have hcn : c ≤ (n : ℝ) := hn₀.trans (by exact_mod_cast hn)
    have hnpos : (0 : ℝ) < n := by linarith
    have hfac : 0 ≤ 1 - c / n := by
      rw [sub_nonneg, div_le_one hnpos]
      exact hcn
    have hstep : (1 - c / n) * u n + d / n ^ 2 ≤ (1 - c / n) * (K / n) + d / n ^ 2 := by
      gcongr
    have hval : (1 - c / n) * (K / n) + d / n ^ 2 = (K * (n - c) + d) / n ^ 2 := by
      field_simp
    have hfinal : (K * (n - c) + d) / n ^ 2 ≤ K / ((n + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith [mul_nonneg hnpos.le (sub_nonneg.2 hKd)]
    exact (hu n hn).trans (hstep.trans (hval ▸ hfinal))

end MetaMathlibExt
