/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.OddHarmonicPeriods
import Mathlib.Tactic.LinearCombination

/-!
# Binomial weights for odd harmonic periods at integer shifts

As in `HyperharmonicEulerSumsChooseCentralBinomOddMultipleHarmonicThreeQuarterSumMem`,
reduce the weight by writing `n - m = (n + a) - (m + a)` in the binomial recurrence.
Here `n + a` can vanish, but both powers of it in the recurrence have positive exponents.
-/

namespace MetaMathlibExt

/-- **Odd harmonic central binomial sums with weight $\binom{n}{m}$ at integer shifts.** Let
$k, m \ge 0$ and $p > m$ be integers, let $a$ be an integer with $a > -k$, and let $O_n(k)$
denote the depth-$k$ odd harmonic number. Then the series of real numbers
$$\sum_{n \ge 0} \binom{n}{m} \frac{\binom{2n}{n} O_n(k)}{4^n (n + a)^p}$$
converges, and its sum lies in the algebra $\mathbb{Q}[\log 2, \pi^2, \zeta(3), \zeta(5), \dots]$
viewed inside $\mathbb{C}$. The terms with $n < k$ are $0$, since $O_n(k) = 0$ for $n < k$, so
this is also the sum over $n \ge k$.

Source: Paul Thomas Young, *Parametric Euler Sums of Generalized Hyperharmonic Numbers*,
INTEGERS 26 (2026), Article A81, Corollary 4, first part (`integers-2026-A81-cor-4`). -/
public theorem choose_centralBinom_oddMultipleHarmonic_sum_mem_eulerSumPeriodAlgebra
    (k p m : ℕ) (hmp : m < p) (a : ℤ) (ha : -(k : ℤ) < a) :
    Summable (fun n : ℕ => (n.choose m : ℝ) * ((2 * n).choose n : ℝ) *
        oddMultipleHarmonic k n / (4 ^ n * ((n : ℝ) + a) ^ p)) ∧
      ((∑' n : ℕ, (n.choose m : ℝ) * ((2 * n).choose n : ℝ) * oddMultipleHarmonic k n /
          (4 ^ n * ((n : ℝ) + a) ^ p) : ℝ) : ℂ) ∈ eulerSumPeriodAlgebra := by
  let f (m p n : ℕ) : ℝ := (n.choose m : ℝ) * ((2 * n).choose n : ℝ) *
    oddMultipleHarmonic k n / (4 ^ n * ((n : ℝ) + a) ^ p)
  change Summable (f m p) ∧ ((∑' n, f m p n : ℝ) : ℂ) ∈ eulerSumPeriodAlgebra
  induction m generalizing p with
  | zero =>
    simpa only [f, Nat.choose_zero_right, Nat.cast_one, one_mul] using
      centralBinom_oddMultipleHarmonic_sum_mem_eulerSumPeriodAlgebra k p hmp a ha
  | succ m ih =>
    obtain _ | p := p
    · omega
    obtain ⟨hs, hS⟩ := ih p (by omega)
    obtain ⟨ht, hT⟩ := ih (p + 1) (by omega)
    have step (n : ℕ) : f (m + 1) (p + 1) n =
        (f m p n - (m + a : ℝ) * f m (p + 1) n) / (m + 1 : ℝ) := by
      dsimp only [f]
      by_cases hn : (n : ℝ) + a = 0
      · simp [hn, zero_pow (show p ≠ 0 by omega)]
      have hc := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq n m)
      rw [Nat.choose_succ_succ'] at hc
      push_cast at hc
      rw [pow_succ]
      field_simp
      linear_combination -((2 * n).choose n : ℝ) * oddMultipleHarmonic k n * hc
    have hsum := ((hs.hasSum.sub (ht.hasSum.mul_left (m + a : ℝ))).div_const
      (m + 1 : ℝ)).congr_fun step
    refine ⟨hsum.summable, ?_⟩
    rw [hsum.tsum_eq, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, div_eq_mul_inv]
    have hq (q : ℚ) : (q : ℂ) ∈ eulerSumPeriodAlgebra := eulerSumPeriodAlgebra.algebraMap_mem q
    refine mul_mem (sub_mem hS (mul_mem ?_ hT)) ?_
    · simpa using hq (m + a)
    · simpa using hq (m + 1)⁻¹

end MetaMathlibExt
