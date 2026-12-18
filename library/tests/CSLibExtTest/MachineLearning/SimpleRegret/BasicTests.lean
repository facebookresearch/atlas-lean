/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.SimpleRegret.Basic
import all CSLibExtTest.MachineLearning.Bandit.CanonicalModelTests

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

theorem ν01_mean (i : Fin 2) : ν01.mean i = ![0, 1] i :=
  diracBandit_mean _ i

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
  rw [integral_cumulativeRegret (diracBandit_hasFiniteMeans _),
    regret_constPolicy _ (diracBandit_hasFiniteMeans _), ν01_maxMean, ν01_mean]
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
    (diracBandit_hasFiniteMeans _) _ hn, regret_constPolicy _ (diracBandit_hasFiniteMeans _),
    ν01_maxMean, ν01_mean]
  simp

/-- Allocating by the worse arm, the pull-frequency recommendation recommends it with probability
`1`, and the expected simple regret after `n ≥ 1` rounds is `1 = n / n`. -/
example {n : ℕ} (hn : n ≠ 0) :
    ∫ x, simpleRegret ν01 x ∂forecastLaw ν01 (pullFrequencyForecaster (constPolicy 0)) n = 1 := by
  rw [integral_simpleRegret_pullFrequencyForecaster_eq_regret_div
    (diracBandit_hasFiniteMeans _) _ hn, regret_constPolicy _ (diracBandit_hasFiniteMeans _),
    ν01_maxMean, ν01_mean]
  simp [hn]

end CSLibExtTest.MachineLearning.SimpleRegret
