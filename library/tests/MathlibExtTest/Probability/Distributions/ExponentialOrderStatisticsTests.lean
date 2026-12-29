/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Distributions.ExponentialOrderStatistics
import MathlibExt.Probability.Distributions.ExponentialMaximum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-!
# Tests for the waiting time until `n` of `n + b` exponential times are over

* One needed time (`n = 1`) and a rate `r > 0`: `meanWaitingTime 1 b r = 1/((b + 1) r)`.
* No needed time (`n = 0`) or the rate `0`: the number is `0`.
* No spare (`b = 0`), `n ≥ 1` and `r > 0`: for `n` independent measurable times with the exponential
  law of rate `r`, the mean of the largest is `(1 + 1/2 + ⋯ + 1/n)/r`.
* `n = 8` with `b = 0, 1, 2, 8`: `meanWaitingTime 8 b r` is `761/280`, `4609/2520`, `3601/2520` and
  `95549/144144`, divided by `r`.
* For `n = 8` and `r > 0`, the first spare lowers `meanWaitingTime 8 b r` by `8/(9 r)` and the
  second by `2/(5 r)`.
* `b = n ≥ 1` spares and `r > 0`: `r · meanWaitingTime n n r ≤ log 2 < 7/10`.
* For `n = 2` and `b = 0, 1, 2`: `(2 + b) · meanWaitingTime 2 b r` is `3/r`, `5/(2 r)` and `7/(3
  r)`.


-/

open Finset MeasureTheory ProbabilityTheory Real
open MathlibExt.Probability.Statistics.Measurement
open MathlibExt.Probability.Distributions.ExponentialOrderStatistics

namespace MathlibExtTest.Probability.Distributions.ExponentialOrderStatistics

/-- **For one needed time, $b$ spares and a rate $r > 0$, the number
$W(1, b, r) = \frac{1}{r}\sum_{k=b+1}^{b+1} \frac{1}{k}$ is $1/((b + 1) r)$.** -/
theorem one_needed (b : ℕ) {r : ℝ} (hr : 0 < r) :
    meanWaitingTime 1 b r = 1 / (((b : ℝ) + 1) * r) := by
  rw [meanWaitingTime, add_comm 1 b, Nat.Ioc_succ_singleton, sum_singleton]
  push_cast
  field_simp

/-- **For natural numbers $n$ and $b$ and a real $r$, the number
$W(n, b, r) = \frac{1}{r}\sum_{k=b+1}^{n+b} \frac{1}{k}$ is $0$ when $n = 0$, and $0$ when $r = 0$
by the convention $x/0 = 0$.** -/
theorem degenerate (n b : ℕ) (r : ℝ) :
    meanWaitingTime 0 b r = 0 ∧ meanWaitingTime n b 0 = 0 := by
  simp [meanWaitingTime]

-- The `n`-th smallest of `n` values is their largest.
private theorem orderStatistic_last {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    orderStatistic x ⟨n - 1, by omega⟩ = ⨆ j, x j := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have key : ∀ t, orderStatistic x ⟨n - 1, by omega⟩ ≤ t ↔ ⨆ j, x j ≤ t := fun t => by
    rw [orderStatistic_le_iff, ciSup_le_iff (Set.finite_range x).bddAbove]
    simp only [Nat.sub_add_cancel hn]
    constructor
    · intro h j
      have hc : (univ.filter fun k => x k ≤ t) = univ := by
        refine eq_univ_of_card _ ?_
        have := card_filter_le univ fun k => x k ≤ t
        simp only [card_univ, Fintype.card_fin] at this ⊢
        omega
      have hj : j ∈ univ.filter fun k => x k ≤ t := by
        rw [hc]
        exact mem_univ j
      exact (mem_filter.1 hj).2
    · intro h
      rw [filter_true_of_mem fun j _ => h j, card_univ, Fintype.card_fin]
  exact le_antisymm ((key _).2 le_rfl) ((key _).1 le_rfl)

/-- **For $n \ge 1$ independent measurable random variables with the exponential law of a common
rate $r > 0$ on a probability space, the mean of their largest value is
$\frac{1}{r}\sum_{k=1}^{n} \frac{1}{k}$.** -/
theorem no_spare {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ} {r : ℝ} (hr : 0 < r) (hX : ∀ j, Measurable (X j))
    (hlaw : ∀ j, HasLaw (X j) (expMeasure r) μ) (hind : iIndepFun X μ) :
    ∫ ω, ⨆ j, X j ω ∂μ = (∑ k ∈ Icc 1 n, (k : ℝ)⁻¹) / r := by
  have h := (mean_waiting_time (b := 0) hn hr hX hlaw hind).1
  simp only [orderStatistic_last hn] at h
  have hI : Ioc 0 n = Icc 1 n := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [h, meanWaitingTime, add_zero, hI]

/-- **For $n = 8$ and every real $r$, the number $W(8, b, r) = \frac{1}{r}\sum_{k=b+1}^{8+b}
\frac{1}{k}$ is $761/(280 r)$ for $b = 0$, $4609/(2520 r)$ for $b = 1$, $3601/(2520 r)$ for $b = 2$
and $95549/(144144 r)$ for $b = 8$, with $x/0 = 0$.** -/
theorem eight_needed (r : ℝ) :
    meanWaitingTime 8 0 r = 761 / 280 / r ∧ meanWaitingTime 8 1 r = 4609 / 2520 / r ∧
      meanWaitingTime 8 2 r = 3601 / 2520 / r ∧
      meanWaitingTime 8 8 r = 95549 / 144144 / r := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [meanWaitingTime] <;> congr 1 <;>
    simp [Finset.sum_Ioc_succ_top] <;> norm_num

/-- **For $n = 8$ and a real $r > 0$, with $W(8, b, r) = \frac{1}{r}\sum_{k=b+1}^{8+b} \frac{1}{k}$,
the first spare lowers $W$ by $8/(9r)$ and the second one by $2/(5r)$.** -/
theorem eight_needed_saving {r : ℝ} (hr : 0 < r) :
    meanWaitingTime 8 0 r - meanWaitingTime 8 1 r = 8 / (9 * r) ∧
      meanWaitingTime 8 1 r - meanWaitingTime 8 2 r = 2 / (5 * r) := by
  have h0 := (extra_spare 8 0 hr).1
  have h1 := (extra_spare 8 1 hr).1
  push_cast at h0 h1
  refine ⟨h0.trans ?_, h1.trans ?_⟩ <;> field_simp <;> ring

/-- **For $n \ge 1$, $b = n$ spares and a real $r > 0$, $r$ times
$W(n, n, r) = \frac{1}{r}\sum_{k=n+1}^{2n} \frac{1}{k}$ is at most $\log 2$, which is less than
$7/10$.** -/
theorem as_many_spares {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    r * meanWaitingTime n n r ≤ log 2 ∧ log 2 < 7 / 10 := by
  refine ⟨?_, lt_trans log_two_lt_d9 (by norm_num)⟩
  have h := (log_bounds n n hr).2.1 hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have e : ((n + n : ℕ) : ℝ) / n = 2 := by push_cast; field_simp; ring
  rwa [e] at h

/-- **For $n = 2$ and every real $r$, the product $(2 + b)\,W(2, b, r)$ with
$W(2, b, r) = \frac{1}{r}\sum_{k=b+1}^{2+b} \frac{1}{k}$ is $3/r$, $5/(2r)$ and $7/(3r)$ for
$b = 0, 1, 2$, with $x/0 = 0$.** -/
theorem two_needed_machine_time (r : ℝ) :
    ((2 + 0 : ℕ) : ℝ) * meanWaitingTime 2 0 r = 3 / r ∧
      ((2 + 1 : ℕ) : ℝ) * meanWaitingTime 2 1 r = 5 / 2 / r ∧
      ((2 + 2 : ℕ) : ℝ) * meanWaitingTime 2 2 r = 7 / 3 / r := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [meanWaitingTime] <;>
    simp [Finset.sum_Ioc_succ_top] <;> ring

end MathlibExtTest.Probability.Distributions.ExponentialOrderStatistics
