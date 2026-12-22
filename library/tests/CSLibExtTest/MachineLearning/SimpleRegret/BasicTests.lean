/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.SimpleRegret.Basic
import CSLibExtTest.MachineLearning.Bandit.CanonicalModelTests

/-!
# Simple regret tests

Checks of the simple regret on concrete instances and edge cases: a two-armed bandit with
point-mass rewards $0$ and $1$; a forecaster that always pulls the best arm and always recommends
the worse one, whose expected simple regret is $1$ while its cumulative regret is $0$; the converse
pointwise situation, where the cumulative regret of two rounds is $2$ although each recommendation
has simple regret $0$; the deterministic special case of the expectation formula; the pull
frequencies of an explicit history; the convention after $0$ rounds; and the identity
$\mathbb{E}[r_n] = \mathbb{E}[R_n]/n$ for the pull-frequency recommendation.
-/

namespace CSLibExtTest.MachineLearning.SimpleRegret

open MeasureTheory ProbabilityTheory Finset Cslib.MachineLearning.Bandit
  Cslib.MachineLearning.SimpleRegret CSLibExtTest.MachineLearning.Bandit

/-- The two-armed bandit whose arm `0` always pays `0` and arm `1` always pays `1`. -/
noncomputable abbrev ν01 : StochasticBandit 2 := diracBandit ![0, 1]

theorem ν01_mean (i : Fin 2) : ν01.mean i = ![0, 1] i := by
  simp [StochasticBandit.mean, diracBandit]

theorem ν01_hasFiniteMeans : ν01.HasFiniteMeans := fun _ ↦ integrable_dirac (by simp)

/-- Under the policy that always pulls arm `i`, the expected mean of the arm of every round is the
mean of arm `i`. -/
theorem integral_mean_constPolicy_ν01 (i : Fin 2) {n : ℕ} (t : Fin n) :
    ∫ h, ν01.mean (h t).1 ∂canonicalLaw ν01 (constPolicy i) n = ν01.mean i := by
  have hm : StronglyMeasurable (fun q : History 2 t × Fin 2 ↦ ν01.mean q.2) :=
    ((measurable_of_countable ν01.mean).comp measurable_snd).stronglyMeasurable
  have hint : Integrable (fun q : History 2 t × Fin 2 ↦ ν01.mean q.2)
      (canonicalLaw ν01 (constPolicy i) t ⊗ₘ (constPolicy i).kernel t) :=
    (integrable_const (∑ j, |ν01.mean j|)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun q ↦ single_le_sum (f := fun j ↦ |ν01.mean j|) (fun _ _ ↦ abs_nonneg _)
        (mem_univ q.2))
  rw [← integral_map (History.measurable_take_action t).aemeasurable hm.aestronglyMeasurable,
    map_take_action_canonicalLaw, Measure.integral_compProd hint]
  simp [constPolicy]

/-- The regret of the policy that always pulls arm `i` is `n (μ* - μ_i)`. -/
theorem regret_constPolicy_ν01 (i : Fin 2) (n : ℕ) :
    regret ν01 (constPolicy i) n = n * (ν01.maxMean - ν01.mean i) := by
  rw [regret, integral_finsetSum _ fun t _ ↦ integrable_reward ν01 _ ν01_hasFiniteMeans t]
  simp [integral_reward ν01 _ ν01_hasFiniteMeans, integral_mean_constPolicy_ν01, mul_sub]

theorem ν01_maxMean : ν01.maxMean = 1 := by
  refine le_antisymm (sup'_le _ _ fun i _ ↦ ?_) ?_
  · rw [ν01_mean]
    fin_cases i <;> simp
  · simpa [ν01_mean] using ν01.mean_le_maxMean 1

/-- The gap of the worse arm is `1`, that of the best arm `0`. -/
example {n : ℕ} (h : History 2 n) : simpleRegret ν01 (h, 0) = 1 := by
  simp [simpleRegret, ν01_maxMean, ν01_mean]

example {n : ℕ} (h : History 2 n) : simpleRegret ν01 (h, 1) = 0 := by
  simp [simpleRegret, ν01_maxMean, ν01_mean]

/-! ## Simple regret against cumulative regret -/

/-- The forecaster that always pulls the best arm `1` and always recommends the worse arm `0`. -/
noncomputable def badRecommender : Forecaster 2 where
  allocation := constPolicy 1
  recommendation _ := Kernel.const _ (Measure.dirac 0)
  isMarkovKernel_recommendation _ := inferInstance

/-- Its expected simple regret is `1` at every round, by the expectation formula. -/
example (n : ℕ) : ∫ x, simpleRegret ν01 x ∂forecastLaw ν01 badRecommender n = 1 := by
  rw [integral_simpleRegret]
  simp [badRecommender, ν01_maxMean, ν01_mean, Fin.sum_univ_two]

/-- The same value from the deterministic special case, with the constant recommendation `0`. -/
example (n : ℕ) : ∫ x, simpleRegret ν01 x ∂forecastLaw ν01 badRecommender n = 1 := by
  rw [integral_simpleRegret_of_deterministic ν01 badRecommender n (J := fun _ ↦ 0)
    measurable_const (Kernel.ext fun h ↦ by simp [badRecommender, Kernel.deterministic_apply])]
  simp [ν01_maxMean, ν01_mean]

/-- Its allocation never pulls a suboptimal arm, so its regret is `0` at every horizon. -/
example (n : ℕ) : ∫ h, cumulativeRegret ν01 h ∂canonicalLaw ν01 (constPolicy 1) n = 0 := by
  rw [integral_cumulativeRegret ν01_hasFiniteMeans,
    regret_constPolicy_ν01, ν01_maxMean, ν01_mean]
  simp

/-- A history of two rounds that pulls the worse arm `0` twice. -/
noncomputable def hBad : History 2 2 := ![(0, 0), (0, 0)]

/-- Its cumulative regret is `2`, although recommending arm `1` after each round has simple
regret `0`: the cumulative regret is not the sum of the simple regrets. -/
example : cumulativeRegret ν01 hBad = 2 ∧
    simpleRegret ν01 (Fin.take 1 (by omega) hBad, 1) +
      simpleRegret ν01 (hBad, 1) = 0 := by
  constructor
  · simp [cumulativeRegret, hBad, ν01_maxMean, ν01_mean, Fin.sum_univ_two]
  · simp [simpleRegret, ν01_maxMean, ν01_mean]

/-- With no rounds, the cumulative regret is `0`. -/
example (h : History 2 0) : cumulativeRegret ν01 h = 0 := by
  simp [cumulativeRegret]

/-! ## The pull-frequency recommendation -/

/-- A history of two rounds that pulls arm `0` and then arm `1`. -/
noncomputable def h01 : History 2 2 := ![(0, 0), (1, 1)]

example : (pullFrequencies 2 h01).real {0} = 1 / 2 := by
  rw [pullFrequencies_real_singleton (by norm_num)]
  simp [show pullCount 0 h01 = 1 by decide]

example : (pullFrequencies 2 hBad).real {1} = 0 := by
  rw [pullFrequencies_real_singleton (by norm_num)]
  simp [show pullCount 1 hBad = 0 by decide]

/-- After `0` rounds the pull-frequency recommendation is arm `0`. -/
example (h : History 2 0) : pullFrequencies 0 h = Measure.dirac 0 := by
  simp [pullFrequencies]

/-- Allocating by the best arm and recommending by pull frequencies gives expected simple regret
`0` after `n ≥ 1` rounds, the expected cumulative regret divided by `n`. -/
example {n : ℕ} (hn : n ≠ 0) :
    ∫ x, simpleRegret ν01 x ∂forecastLaw ν01 (pullFrequencyForecaster (constPolicy 1)) n = 0 := by
  rw [integral_simpleRegret_pullFrequencyForecaster_eq_regret_div
    ν01_hasFiniteMeans _ hn, regret_constPolicy_ν01,
    ν01_maxMean, ν01_mean]
  simp

/-- Allocating by the worse arm, the pull-frequency recommendation recommends it with probability
`1`, and the expected simple regret after `n ≥ 1` rounds is `1 = n / n`. -/
example {n : ℕ} (hn : n ≠ 0) :
    ∫ x, simpleRegret ν01 x ∂forecastLaw ν01 (pullFrequencyForecaster (constPolicy 0)) n = 1 := by
  rw [integral_simpleRegret_pullFrequencyForecaster_eq_regret_div
    ν01_hasFiniteMeans _ hn, regret_constPolicy_ν01,
    ν01_maxMean, ν01_mean]
  simp [hn]

end CSLibExtTest.MachineLearning.SimpleRegret
