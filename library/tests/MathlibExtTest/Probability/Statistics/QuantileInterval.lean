/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.QuantileInterval
import Mathlib.Tactic.NormNum

/-!
# Tests for intervals between order statistics that contain a quantile

* The smallest and the largest of $5$ independent draws of one law contain its median with
  probability at least $15/16$, and the half-open interval contains a point $q$ with
  $P(X_m \le q) = 1/2$ with probability exactly $15/16$.
* The second smallest and the second largest of $10$ independent draws of one law contain its median
  with probability at least $501/512$.

The examples assume independent measurable draws on a probability space, with $P(X_m \le q) = 1/2$
for every $m$ in the first, and with one law $\nu$ in the other two; every other hypothesis is
proved.
-/

namespace MathlibExtTest.Probability.Statistics.QuantileInterval

open MeasureTheory ProbabilityTheory Finset MathlibExt.Probability.Statistics.Measurement
  MathlibExt.Probability.Statistics.QuantileInterval

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- For $5$ independent draws with $P(X_m \le q) = 1/2$, $X_{(1)} \le q < X_{(5)}$ has probability
$15/16$. -/
example {X : Fin 5 → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ) {q : ℝ}
    (hp : ∀ j, μ.real {ω | X j ω ≤ q} = 1 / 2) :
    μ.real {ω | orderStatistic (fun j => X j ω) 0 ≤ q ∧ q < orderStatistic (fun j => X j ω) 4} =
      15 / 16 := by
  rw [measureReal_interval_eq hX hind hp (by decide)]
  simp [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose]
  norm_num

/-- For $5$ independent draws of one law $\nu$, the smallest and the largest contain its median, the
quantile at the level $1/2$, with probability at least $15/16$. -/
example {X : Fin 5 → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hlaw : ∀ j, μ.map (X j) = ν) :
    15 / 16 ≤ μ.real {ω | orderStatistic (fun j => X j ω) 0 ≤ cdfQuantile ν (1 / 2) ∧
      cdfQuantile ν (1 / 2) ≤ orderStatistic (fun j => X j ω) 4} := by
  refine le_trans (le_of_eq ?_) (le_measureReal_interval hX hind hlaw ⟨by norm_num, by norm_num⟩
    (a := 0) (b := 4) (by decide))
  simp [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose]
  norm_num

/-- For $10$ independent draws of one law $\nu$, the second smallest and the second largest contain
its median with probability at least $501/512$. -/
example {X : Fin 10 → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hlaw : ∀ j, μ.map (X j) = ν) :
    501 / 512 ≤ μ.real {ω | orderStatistic (fun j => X j ω) 1 ≤ cdfQuantile ν (1 / 2) ∧
      cdfQuantile ν (1 / 2) ≤ orderStatistic (fun j => X j ω) 8} := by
  refine le_trans (le_of_eq ?_) (le_measureReal_interval hX hind hlaw ⟨by norm_num, by norm_num⟩
    (a := 1) (b := 8) (by decide))
  simp [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose]
  norm_num

end MathlibExtTest.Probability.Statistics.QuantileInterval
