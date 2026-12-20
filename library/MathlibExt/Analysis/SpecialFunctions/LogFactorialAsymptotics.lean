/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Tactic

/-!
# First-order asymptotics of `log n!`

Mathlib's sum-integral comparisons (`Real.le_sum_log`, `Real.sum_log_le`) give
`n log n - n - log n + 1 ≤ log n! ≤ n log n - n + log n + 1` for `n ≥ 1`, so
`log n! = n log n - n + O(log n)`. This module records the two first-order limits this gives:

* `tendsto_log_factorial_div_sub_log`: `log n! / n - log n → -1`;
* `tendsto_log_factorial_two_mul_sub_div_sub_log`: `(log (2n)! - log n!) / n - log n → 2 log 2 - 1`.

In terms of averages, the first says that `(1/n) ∑_{k=1}^{n} log (k/n) → ∫_0^1 log x dx = -1`,
and the second that `(1/n) ∑_{k=1}^{n} log (1 + k/n) → ∫_1^2 log x dx = 2 log 2 - 1`.
-/

@[expose] public section

open Filter Topology

namespace MathlibExt.Analysis.SpecialFunctions.LogFactorialAsymptotics

open Real Nat

/-- The two-sided bound `|log n! - (n log n - n) - 1| ≤ log n` for `n ≥ 1`, from Mathlib's
sum-integral comparisons. -/
private lemma log_factorial_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n - Real.log n + 1 ≤ Real.log (n ! : ℝ) ∧
      Real.log (n ! : ℝ) ≤ (n : ℝ) * Real.log n - n + Real.log n + 1 := by
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hfloor : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
  have h1 := Real.le_sum_log hx
  have h2 := Real.sum_log_le hx
  rw [hfloor, Real.sum_log_eq_log_factorial] at h1 h2
  exact ⟨h1, h2⟩

/-- `log n / n → 0` along the natural numbers. -/
private lemma tendsto_log_div_self_nat :
    Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  refine h.congr fun n => ?_
  simp

/-- **$\log n!$ is $n \log n - n + o(n)$.** For natural numbers $n$,
$\log n! / n - \log n \to -1$ as $n \to \infty$; equivalently
$\frac{1}{n} \sum_{k=1}^{n} \log (k/n) \to -1$, the integral of $\log$ over $(0, 1]$.

Source: derived here, from the bounds
$n \log n - n - \log n + 1 \le \log n! \le n \log n - n + \log n + 1$ ($n \ge 1$) of Mathlib's
`Real.le_sum_log` and `Real.sum_log_le`. -/
theorem tendsto_log_factorial_div_sub_log :
    Tendsto (fun n : ℕ => Real.log (n ! : ℝ) / n - Real.log n) atTop (𝓝 (-1)) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hlog := tendsto_log_div_self_nat
  have hlow : Tendsto (fun n : ℕ => -1 + ((1 : ℝ) / n - Real.log n / n)) atTop (𝓝 (-1)) := by
    simpa using (hinv.sub hlog).const_add (-1 : ℝ)
  have hup : Tendsto (fun n : ℕ => -1 + ((1 : ℝ) / n + Real.log n / n)) atTop (𝓝 (-1)) := by
    simpa using (hinv.add hlog).const_add (-1 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨h1, -⟩ := log_factorial_bounds hn
    have : -1 + ((1 : ℝ) / n - Real.log n / n) = (n * Real.log n - n - Real.log n + 1) / n -
        Real.log n := by
      field_simp
      ring
    rw [this]
    have h3 : (n * Real.log n - n - Real.log n + 1) / n ≤ Real.log (n ! : ℝ) / n :=
      div_le_div_of_nonneg_right h1 hpos.le
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨-, h2⟩ := log_factorial_bounds hn
    have : -1 + ((1 : ℝ) / n + Real.log n / n) = (n * Real.log n - n + Real.log n + 1) / n -
        Real.log n := by
      field_simp
      ring
    rw [this]
    have h3 : Real.log (n ! : ℝ) / n ≤ (n * Real.log n - n + Real.log n + 1) / n :=
      div_le_div_of_nonneg_right h2 hpos.le
    linarith

/-- **The average of $\log (1 + k/n)$ tends to $2 \log 2 - 1$.** For natural numbers $n$,
$(\log (2n)! - \log n!) / n - \log n \to 2 \log 2 - 1$ as $n \to \infty$; equivalently
$\frac{1}{n} \sum_{k=1}^{n} \log (1 + k/n) \to 2 \log 2 - 1$, the integral of $\log$ over
$[1, 2]$.

Source: derived here from `tendsto_log_factorial_div_sub_log`, since for $n \ge 1$ the
expression is $2 f(2n) - f(n) + 2 \log 2$ with $f(m) = \log m! / m - \log m$. -/
theorem tendsto_log_factorial_two_mul_sub_div_sub_log :
    Tendsto (fun n : ℕ => (Real.log ((2 * n) ! : ℝ) - Real.log (n ! : ℝ)) / n - Real.log n)
      atTop (𝓝 (2 * Real.log 2 - 1)) := by
  have hf := tendsto_log_factorial_div_sub_log
  have h2n : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num)
  have key := ((hf.comp h2n).const_mul 2 |>.sub hf).add_const (2 * Real.log 2)
  rw [show (2 : ℝ) * -1 - -1 + 2 * Real.log 2 = 2 * Real.log 2 - 1 by ring] at key
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp]
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog2n : Real.log ((2 * n : ℕ) : ℝ) = Real.log 2 + Real.log n := by
    push_cast
    exact Real.log_mul (by norm_num) hpos.ne'
  rw [hlog2n]
  push_cast
  field_simp
  ring

end MathlibExt.Analysis.SpecialFunctions.LogFactorialAsymptotics
