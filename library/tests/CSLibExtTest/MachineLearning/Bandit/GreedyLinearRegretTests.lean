/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.GreedyLinearRegret

/-!
# Tests for the linear regret of the greedy policy

The greedy policy with ties broken toward arm `0`: it is measurable and meets the hypotheses of
`le_regret_of_greedy`. On the two-armed bandit with a Bernoulli arm `0` of parameter `p` and a
constant arm `1` paying `q`, with `0 < q < p`, its regret is at least `(1 - p) (p - q) (n - 1)`;
for `p = 1/2` and `q = 1/4` this is `(n - 1) / 8`. The general bound for the same bandit, with
`P(X < q) = 1 - p`, gives the same number.
-/

namespace CSLibExtTest.MachineLearning.Bandit.GreedyLinearRegret

open MeasureTheory ProbabilityTheory Set Cslib.MachineLearning.Bandit

/-- The greedy choice: arm `0` in round `1`, arm `1` in round `2`, then the arm with the larger
empirical mean, ties going to arm `0`. -/
noncomputable def greedy (t : ℕ) (h : History 2 t) : Fin 2 :=
  if t = 0 then 0 else if t = 1 then 1 else
    if histMean h (pullCount 1 h) 1 ≤ histMean h (pullCount 0 h) 0 then 0 else 1

theorem measurable_greedy (t : ℕ) : Measurable (greedy t) := by
  have hm : ∀ i : Fin 2, Measurable fun h : History 2 t ↦ histMean h (pullCount i h) i := by
    intro i
    have key : (fun h : History 2 t ↦ histMean h (pullCount i h) i) =
        (fun p : History 2 t × ℕ ↦ histMean p.1 p.2 i) ∘ fun h ↦ (h, pullCount i h) := rfl
    rw [key]
    exact (measurable_from_prod_countable_left fun s ↦ measurable_histMean s i).comp
      (measurable_id'.prodMk (measurable_pullCount i))
  have e : greedy t = fun h ↦ if t = 0 then 0 else if t = 1 then 1 else
      if histMean h (pullCount 1 h) 1 ≤ histMean h (pullCount 0 h) 0 then 0 else 1 := rfl
  rw [e]
  by_cases h0 : t = 0
  · simp only [h0, ↓reduceIte]
    exact measurable_const
  by_cases h1 : t = 1
  · simp only [h1, one_ne_zero, ↓reduceIte]
    exact measurable_const
  simp only [h0, h1, ↓reduceIte]
  exact Measurable.ite (measurableSet_le (hm 1) (hm 0)) measurable_const measurable_const

/-- The greedy policy. -/
noncomputable def greedyPolicy : Policy 2 where
  kernel t := Kernel.deterministic (greedy t) (measurable_greedy t)
  isMarkovKernel_kernel t := Kernel.isMarkovKernel_deterministic (measurable_greedy t)

theorem greedy_zero (h : History 2 0) : greedy 0 h = 0 := by simp [greedy]

theorem greedy_one (h : History 2 1) : greedy 1 h = 1 := by simp [greedy]

theorem greedy_of_lt (t : ℕ) (ht : 2 ≤ t) (h : History 2 t)
    (hlt : histMean h (pullCount 0 h) 0 < histMean h (pullCount 1 h) 1) : greedy t h = 1 := by
  simp [greedy, show t ≠ 0 by omega, show t ≠ 1 by omega, hlt]

/-- The two-armed bandit with a Bernoulli arm `0` of parameter `p` and arm `1` paying `q`. -/
noncomputable def bandit (p : unitInterval) (q : ℝ) : StochasticBandit 2 where
  law := ![bernoulliMeasure 1 0 p, Measure.dirac q]
  isProbabilityMeasure_law i := by
    fin_cases i
    · change IsProbabilityMeasure (bernoulliMeasure (1 : ℝ) 0 p)
      infer_instance
    · change IsProbabilityMeasure (Measure.dirac q)
      infer_instance

/-- The Bernoulli bound for the greedy policy. -/
theorem le_regret_greedyPolicy (p : unitInterval) {q : ℝ} (hq0 : 0 < q) (hqp : q < p)
    (n : ℕ) :
    (1 - (p : ℝ)) * ((p : ℝ) - q) * ((n : ℝ) - 1) ≤ regret (bandit p q) greedyPolicy n :=
  (le_regret_of_greedy (bandit p q) greedyPolicy rfl measurable_greedy (fun _ ↦ rfl)
    greedy_zero greedy_one greedy_of_lt n).2 p rfl hq0 hqp

/-- For `p = 1/2` and `q = 1/4`, the regret after `n` rounds is at least `(n - 1) / 8`. -/
example (n : ℕ) :
    ((n : ℝ) - 1) / 8 ≤
      regret (bandit ⟨1 / 2, by norm_num, by norm_num⟩ (1 / 4)) greedyPolicy n := by
  have h := le_regret_greedyPolicy ⟨1 / 2, by norm_num, by norm_num⟩ (q := 1 / 4) (by norm_num)
    (by change (1 / 4 : ℝ) < 1 / 2; norm_num) n
  change (1 - (1 / 2 : ℝ)) * (1 / 2 - 1 / 4) * ((n : ℝ) - 1) ≤ _ at h
  linarith

/-- The general bound on the same bandit: the Bernoulli arm pays less than `q` with probability
`1 - p`, and its mean is `p`. -/
example (p : unitInterval) {q : ℝ} (hqp : q < p) (n : ℕ) :
    ((bandit p q).law 0).real (Iio q) * ((bandit p q).mean 0 - q) * ((n : ℝ) - 1) ≤
      regret (bandit p q) greedyPolicy n := by
  refine (le_regret_of_greedy (bandit p q) greedyPolicy rfl measurable_greedy (fun _ ↦ rfl)
    greedy_zero greedy_one greedy_of_lt n).1 ?_ ?_
  · change Integrable (fun y : ℝ ↦ y) (bernoulliMeasure 1 0 p)
    exact integrable_bernoulliMeasure 1 0 p _
  · change q < ∫ y, y ∂bernoulliMeasure 1 0 p
    simpa [integral_bernoulliMeasure] using hqp

end CSLibExtTest.MachineLearning.Bandit.GreedyLinearRegret
