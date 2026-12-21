/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.CanonicalModel
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.WithDensity

/-!
# Simple regret of a forecaster

A forecaster for a stochastic bandit with $k \ge 1$ arms, in the pure exploration setting, pulls
arms by an allocation policy and, after $n$ rounds, recommends an arm $J_n$, drawn from a
probability distribution over the arms that depends on the history of those $n$ rounds. It is
judged by the simple regret $r_n = \mu^* - \mu_{J_n} = \Delta_{J_n}$, the gap of the recommended
arm, rather than by the cumulative regret $R_n = \sum_{t=1}^{n} (\mu^* - \mu_{I_t})$ of the arms
$I_t$ it pulls.

## Main definitions

* The forecaster: an allocation policy, and for each number $n$ of rounds a Markov kernel from
  the histories of $n$ rounds to the arms, the recommendation.
* The joint law of the history of $n$ rounds and of the recommendation $J_n$.
* The simple regret $r_n = \Delta_{J_n}$ and the cumulative regret
  $R_n = \sum_{t=1}^{n} \Delta_{I_t}$, for every $n \ge 0$, with $R_0 = 0$.
* The pull-frequency recommendation, which after $n \ge 1$ rounds puts probability $T_i(n)/n$ on
  arm $i$, and after $0$ rounds recommends arm $0$.

## Main results

* For every forecaster and every $n \ge 0$,
  $\mathbb{E}[r_n] = \sum_j \Delta_j \, \mathbb{E}[p_{j,n}]$, where $p_{j,n}$ is the probability
  that the recommendation after the history of $n$ rounds is arm $j$; for a recommendation that is
  a function $J$ of the history, $\mathbb{E}[r_n] = \mathbb{E}[\Delta_J]$.
* For finite means and every $n \ge 0$, $\mathbb{E}[R_n]$ is the regret of the allocation policy.
* For the pull-frequency recommendation and $n \ge 1$,
  $\mathbb{E}[r_n] = \mathbb{E}[R_n]/n$.

## Conventions

As in the canonical bandit model of this library, arms are numbered $0, \dots, k - 1$ and the
history of $n$ rounds is the sequence of the $n$ arm–reward pairs. The recommendation after $n$
rounds is modelled for every $n \ge 0$; after $0$ rounds it sees only the empty history. Only the
joint law of the history of $n$ rounds and of $J_n$ is modelled, which is all that $r_n$ depends
on; the recommendations at different $n$ are not coupled. The means are Bochner integrals, so an
arm whose reward law has no finite mean has mean $0$.

## References

* [S. Bubeck, R. Munos and G. Stoltz, *Pure exploration in finitely-armed and continuous-armed
  bandits* (Section 2, pp. 4–5, and Section 3, pp. 6–8)][pure2011bubeck]
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit
open scoped ENNReal

namespace Cslib.MachineLearning.SimpleRegret

variable {k : ℕ}

/-- **Forecaster for a stochastic bandit.** Fix $k$ arms, numbered $0, \dots, k - 1$. A forecaster
is a pair of an allocation policy and a recommendation strategy. The allocation policy chooses the
arm $I_{t+1}$ of round $t + 1$ from a probability distribution that depends on the history of the
first $t$ rounds, their arms and rewards. The recommendation strategy gives, for every number
$n \ge 0$ of rounds, a Markov kernel from the histories of $n$ rounds to the arms: after the
history $h$ of the first $n$ rounds, the recommendation $J_n$ is drawn from the probability
distribution $p_n(h)$ over the arms, measurably in $h$. Both choices may randomize, given the
history, and a deterministic recommendation is the case where every $p_n(h)$ is a point mass.

Source: [S. Bubeck, R. Munos and G. Stoltz, *Pure exploration in finitely-armed and
continuous-armed bandits* (Section 2 and Figure 1, pp. 4–5)][pure2011bubeck], where the rounds are
numbered from $1$ and an arm is recommended after every round $t \ge 1$; the
recommendation after $0$ rounds is an addition here. -/
structure Forecaster (k : ℕ) where
  /-- The allocation policy, which chooses the arm of each round. -/
  allocation : Policy k
  /-- The recommendation after n rounds, a kernel from the histories of n rounds to the arms. -/
  recommendation : (n : ℕ) → Kernel (History k n) (Fin k)
  /-- Each recommendation is a probability distribution over the arms. -/
  isMarkovKernel_recommendation : ∀ n, IsMarkovKernel (recommendation n)

attribute [instance] Forecaster.isMarkovKernel_recommendation

/-- **Joint law of the history and the recommendation.** For a stochastic bandit with $k$ arms, a
forecaster with allocation policy $\pi$ and recommendation kernels $p_n$, and a number $n$ of
rounds, this is the law of the pair $(W_n, J_n)$ of the history $W_n$ of the first $n$ rounds and
of the recommendation $J_n$ after them: $W_n$ has the law of the canonical bandit model of $\pi$
over $n$ rounds, and given $W_n = h$, the arm $J_n$ has law $p_n(h)$. It is a probability measure
on the pairs of a history of $n$ rounds and an arm.

Source: [S. Bubeck, R. Munos and G. Stoltz, *Pure exploration in finitely-armed and
continuous-armed bandits* (Section 2 and Figure 1, pp. 4–5)][pure2011bubeck]. -/
noncomputable def forecastLaw (ν : StochasticBandit k) (F : Forecaster k) (n : ℕ) :
    Measure (History k n × Fin k) :=
  canonicalLaw ν F.allocation n ⊗ₘ F.recommendation n

instance instIsProbabilityMeasureForecastLaw (ν : StochasticBandit k) (F : Forecaster k)
    (n : ℕ) : IsProbabilityMeasure (forecastLaw ν F n) := by
  unfold forecastLaw
  infer_instance

/-- **Simple regret of a forecaster.** Let $k \ge 1$ arms be given, arm $i$ with a probability
distribution $P_i$ over $\mathbb{R}$ with mean $\mu_i$, each pull of arm $i$ returning a reward with
law $P_i$, independent of the earlier rewards. A forecaster is an allocation policy together with
a recommendation: at each round $t = 1, 2, \dots$ it pulls an arm $I_t$ chosen from the rewards of
the earlier rounds, observes its reward, and outputs a recommended arm $J_t$, drawn from a
probability distribution over the arms that depends on the rewards of rounds $1, \dots, t$; both
choices may use an external randomization. With $\mu^* = \max_i \mu_i$ and
$\Delta_i = \mu^* - \mu_i$, the simple regret after round $n$ is

$$
r_n = \mu^* - \mu_{J_n} = \Delta_{J_n}.
$$

Here $r_n$ is a function of the pair of the history of the first $n$ rounds and the recommended
arm, whose joint law is that of the forecaster; the arms are numbered $0, \dots, k - 1$, $n = 0$ is
allowed, and an arm whose reward law has no finite mean has mean $0$ by convention.

Source: [S. Bubeck, R. Munos and G. Stoltz, *Pure exploration in finitely-armed and
continuous-armed bandits* (Section 2, pp. 4–5)][pure2011bubeck], which takes $K \ge 2$ arms with
reward distributions over $[0, 1]$, a special case. -/
noncomputable def simpleRegret [NeZero k] (ν : StochasticBandit k) {n : ℕ}
    (x : History k n × Fin k) : ℝ :=
  ν.maxMean - ν.mean x.2

/-- **Cumulative regret of a history.** For a stochastic bandit with $k \ge 1$ arms, means $\mu_i$,
$\mu^* = \max_i \mu_i$ and gaps $\Delta_i = \mu^* - \mu_i$, the cumulative regret of a history of
$n$ rounds whose arms are $I_1, \dots, I_n$ is

$$
R_n = \sum_{t = 1}^{n} (\mu^* - \mu_{I_t}) = \sum_{t = 1}^{n} \Delta_{I_t},
$$

the sum of the gaps of the arms pulled, a function of the arms alone and not of the rewards; it is
$0$ for $n = 0$. An arm whose reward law has no finite first moment has mean $0$ by convention.

Source: [S. Bubeck, R. Munos and G. Stoltz, *Pure exploration in finitely-armed and
continuous-armed bandits* (Section 2, p. 5)][pure2011bubeck]. -/
noncomputable def cumulativeRegret [NeZero k] (ν : StochasticBandit k) {n : ℕ}
    (h : History k n) : ℝ :=
  ∑ t, (ν.maxMean - ν.mean (h t).1)

theorem simpleRegret_nonneg [NeZero k] (ν : StochasticBandit k) {n : ℕ}
    (x : History k n × Fin k) : 0 ≤ simpleRegret ν x :=
  sub_nonneg.2 (ν.mean_le_maxMean x.2)

theorem measurable_simpleRegret [NeZero k] (ν : StochasticBandit k) (n : ℕ) :
    Measurable (simpleRegret ν : History k n × Fin k → ℝ) :=
  measurable_const.sub ((measurable_of_finite ν.mean).comp measurable_snd)

theorem cumulativeRegret_nonneg [NeZero k] (ν : StochasticBandit k) {n : ℕ} (h : History k n) :
    0 ≤ cumulativeRegret ν h :=
  sum_nonneg fun t _ ↦ sub_nonneg.2 (ν.mean_le_maxMean (h t).1)

/- The simple regret is integrable under every probability measure, being bounded by the sum of
the absolute gaps. -/
private theorem integrable_simpleRegret [NeZero k] (ν : StochasticBandit k) {n : ℕ}
    (μ : Measure (History k n × Fin k)) [IsFiniteMeasure μ] :
    Integrable (simpleRegret ν) μ := by
  refine (integrable_const (∑ j, |ν.maxMean - ν.mean j|)).mono'
    (measurable_simpleRegret ν n).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (simpleRegret_nonneg ν x)]
  exact (le_abs_self _).trans
    (single_le_sum (f := fun j ↦ |ν.maxMean - ν.mean j|) (fun j _ ↦ abs_nonneg _) (mem_univ _))

/- The expected simple regret, as the expectation over the history of the expected gap of the
recommendation given that history. -/
private theorem integral_simpleRegret_eq_integral_integral [NeZero k] (ν : StochasticBandit k)
    (F : Forecaster k) (n : ℕ) :
    ∫ x, simpleRegret ν x ∂forecastLaw ν F n =
      ∫ h, ∑ j, (F.recommendation n h).real {j} * (ν.maxMean - ν.mean j)
        ∂canonicalLaw ν F.allocation n := by
  rw [forecastLaw, Measure.integral_compProd (integrable_simpleRegret ν _)]
  refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
  dsimp only
  rw [integral_fintype Integrable.of_finite]
  simp [simpleRegret, smul_eq_mul]

/-- **Expected simple regret of a randomized recommendation.** For a stochastic bandit with
$k \ge 1$ arms, means $\mu_j$, $\mu^* = \max_j \mu_j$ and gaps $\Delta_j = \mu^* - \mu_j$, every
forecaster and every number $n \ge 0$ of rounds,

$$
\mathbb{E}[r_n] = \sum_{j} \Delta_j \, \mathbb{E}[p_{j,n}],
$$

where $r_n = \mu^* - \mu_{J_n} = \Delta_{J_n}$ is the simple regret of the arm $J_n$ recommended
after the first $n$ rounds, and $p_{j,n}$ is the probability that the recommendation after the
history of the first $n$ rounds is arm $j$, a random variable of that history. The expectation
$\mathbb{E}[r_n]$ is taken under the joint law of the history of the first $n$ rounds and the
recommendation, and each $\mathbb{E}[p_{j,n}]$ under the canonical bandit model of the allocation
policy. No assumption on the reward laws is needed; an arm whose reward law has no finite mean has
mean $0$.

Source: [S. Bubeck, R. Munos and G. Stoltz, *Pure exploration in finitely-armed and
continuous-armed bandits* (Section 3, pp. 7–8)][pure2011bubeck], which writes
$p_n = (p_{1,n}, \dots, p_{K,n})$ for the distribution from which $J_n$ is drawn, a random vector
that depends on the arms and rewards of the first $n$ rounds; the formula is derived here. -/
theorem integral_simpleRegret [NeZero k] (ν : StochasticBandit k) (F : Forecaster k) (n : ℕ) :
    ∫ x, simpleRegret ν x ∂forecastLaw ν F n =
      ∑ j, (ν.maxMean - ν.mean j) *
        ∫ h, (F.recommendation n h).real {j} ∂canonicalLaw ν F.allocation n := by
  rw [integral_simpleRegret_eq_integral_integral, integral_finsetSum _ fun j _ ↦ ?_]
  · exact sum_congr rfl fun j _ ↦ by rw [integral_mul_const, mul_comm]
  · refine ((integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun h ↦ ?_)).mul_const _
    · exact ((F.recommendation n).measurable_coe (measurableSet_singleton j)).ennreal_toReal
        |>.aestronglyMeasurable
    · rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one

/-- **Expected simple regret of a deterministic recommendation.** For a stochastic bandit with
$k \ge 1$ arms, means $\mu_j$, $\mu^* = \max_j \mu_j$, gaps $\Delta_j = \mu^* - \mu_j$ and a
number $n \ge 0$ of rounds, let a forecaster recommend after $n$ rounds the arm $J(h)$, for a
measurable map $J$ from the histories of $n$ rounds to the arms, that is, let its recommendation
after the history $h$ be the point mass at $J(h)$. Then
$\mathbb{E}[r_n] = \mathbb{E}[\Delta_{J(W_n)}]$, where $r_n = \mu^* - \mu_{J_n} = \Delta_{J_n}$ is
the simple regret of the arm $J_n$ recommended after the first $n$ rounds and $W_n$ is the history
of the first $n$ rounds under the canonical bandit model of the allocation policy. An arm whose
reward law has no finite first moment has mean $0$ by convention.

Source: [S. Bubeck, R. Munos and G. Stoltz, *Pure exploration in finitely-armed and
continuous-armed bandits* (Section 2, pp. 4–5)][pure2011bubeck], where the recommendation may be
deterministic or use an external randomization. -/
theorem integral_simpleRegret_of_deterministic [NeZero k] (ν : StochasticBandit k)
    (F : Forecaster k) (n : ℕ) {J : History k n → Fin k} (hJ : Measurable J)
    (hF : F.recommendation n = Kernel.deterministic J hJ) :
    ∫ x, simpleRegret ν x ∂forecastLaw ν F n =
      ∫ h, ν.maxMean - ν.mean (J h) ∂canonicalLaw ν F.allocation n := by
  have hm : Measurable fun h : History k n ↦ (h, J h) := measurable_id.prodMk hJ
  rw [forecastLaw, hF, Measure.compProd_deterministic, integral_map hm.aemeasurable
    (measurable_simpleRegret ν n).aestronglyMeasurable]
  rfl

/-- **Expected cumulative regret.** For a stochastic bandit with $k \ge 1$ arms whose reward laws
have finite means, every policy $\pi$ and every number $n \ge 0$ of rounds, the expectation of the
cumulative regret $R_n = \sum_{t = 1}^{n} (\mu^* - \mu_{I_t})$ under the canonical bandit model of
$\pi$ is the regret $n \mu^* - \mathbb{E}\bigl[\sum_{t = 1}^{n} X_t\bigr]$ of $\pi$, where $X_t$ is
the reward of round $t$.

Source: [S. Bubeck, R. Munos and G. Stoltz, *Pure exploration in finitely-armed and
continuous-armed bandits* (Section 2, p. 5)][pure2011bubeck], which considers the expected
cumulative regret $\mathbb{E} R_n$; its expression as the regret is derived here. -/
theorem integral_cumulativeRegret [NeZero k] {ν : StochasticBandit k} (hν : ν.HasFiniteMeans)
    (p : Policy k) (n : ℕ) :
    ∫ h, cumulativeRegret ν h ∂canonicalLaw ν p n = regret ν p n := by
  have hI : ∀ t : Fin n, Integrable (fun h : History k n ↦ ν.maxMean - ν.mean (h t).1)
      (canonicalLaw ν p n) := fun t ↦
    (integrable_const _).sub (integrable_mean_action ν _ t)
  have hR : ∀ t : Fin n, Integrable (fun h : History k n ↦ (h t).2) (canonicalLaw ν p n) :=
    fun t ↦ integrable_reward ν p hν t
  unfold cumulativeRegret
  rw [integral_finsetSum _ fun t _ ↦ hI t, regret,
    integral_finsetSum _ fun t _ ↦ hR t]
  simp_rw [integral_sub (integrable_const _) (integrable_mean_action ν _ _), integral_const,
    probReal_univ, one_smul, integral_reward ν p hν]
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### The pull-frequency recommendation -/

/- The density `(h, i) ↦ T_i / n` of the pull-frequency recommendation with respect to the counting
measure on the arms is measurable. -/
private theorem measurable_pullFrequencyDensity (n : ℕ) :
    Measurable (Function.uncurry fun (h : History k n) (i : Fin k) ↦ (pullCount i h : ℝ≥0∞) / n) :=
  measurable_from_prod_countable_left fun i ↦
    (measurable_from_nat.comp (measurable_pullCount i)).div_const _

/-- **Pull-frequency recommendation.** For $k \ge 1$ arms and a number $n$ of rounds, this is the
recommendation that, after a history of $n \ge 1$ rounds in which arm $i$ was pulled $T_i(n)$
times, puts probability $T_i(n)/n$ on arm $i$, the fraction of the rounds in which it was
pulled; after $0$ rounds it recommends arm $0$. It is a Markov kernel from the histories of $n$
rounds to the arms, and it ignores the rewards.

Source: [S. Bubeck, R. Munos and G. Stoltz, *Pure exploration in finitely-armed and
continuous-armed bandits* (Section 3, p. 6)][pure2011bubeck], which uses it for $n \ge 1$; the
choice after $0$ rounds is a convention of this definition. -/
noncomputable def pullFrequencies [NeZero k] (n : ℕ) : Kernel (History k n) (Fin k) :=
  if n = 0 then Kernel.const _ (Measure.dirac 0)
  else (Kernel.const _ Measure.count).withDensity fun h i ↦ (pullCount i h : ℝ≥0∞) / n

theorem pullFrequencies_zero [NeZero k] (h : History k 0) :
    pullFrequencies 0 h = Measure.dirac 0 := by
  simp [pullFrequencies]

private theorem pullFrequencies_apply_of_ne_zero [NeZero k] {n : ℕ} (hn : n ≠ 0)
    (h : History k n) (s : Finset (Fin k)) :
    pullFrequencies n h s = ∑ i ∈ s, (pullCount i h : ℝ≥0∞) / n := by
  simp only [pullFrequencies, hn, ↓reduceIte]
  rw [Kernel.withDensity_apply' _ (measurable_pullFrequencyDensity n), Kernel.const_apply,
    lintegral_finset]
  simp

instance instIsMarkovKernelPullFrequencies [NeZero k] (n : ℕ) :
    IsMarkovKernel (pullFrequencies (k := k) n) := by
  by_cases hn : n = 0
  · simp only [pullFrequencies, hn, ↓reduceIte]
    infer_instance
  · refine ⟨fun h ↦ ⟨?_⟩⟩
    rw [← Finset.coe_univ, pullFrequencies_apply_of_ne_zero hn]
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul, ← Nat.cast_sum, sum_pullCount]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top n)

theorem pullFrequencies_real_singleton [NeZero k] {n : ℕ} (hn : n ≠ 0) (h : History k n)
    (j : Fin k) : (pullFrequencies n h).real {j} = pullCount j h / n := by
  rw [measureReal_def, ← Finset.coe_singleton, pullFrequencies_apply_of_ne_zero hn]
  simp [ENNReal.toReal_div]

/-- **Forecaster with the pull-frequency recommendation.** For $k \ge 1$ arms and a policy $\pi$,
this is the forecaster whose allocation policy is $\pi$ and which, after $n \ge 1$ rounds,
recommends each arm with probability equal to the fraction $T_i(n)/n$ of the rounds in which $\pi$
pulled it (arm $0$ after $0$ rounds).

Source: [S. Bubeck, R. Munos and G. Stoltz, *Pure exploration in finitely-armed and
continuous-armed bandits* (Section 3, p. 6)][pure2011bubeck]. -/
noncomputable def pullFrequencyForecaster [NeZero k] (π : Policy k) : Forecaster k where
  allocation := π
  recommendation := pullFrequencies
  isMarkovKernel_recommendation _ := inferInstance

/-- **The pull-frequency recommendation turns cumulative into simple regret.** For a stochastic
bandit with $k \ge 1$ arms, means $\mu_i$, $\mu^* = \max_i \mu_i$ and gaps
$\Delta_i = \mu^* - \mu_i$, every policy $\pi$ and every number $n \ge 1$ of rounds, the forecaster
that allocates by $\pi$ and puts probability $T_i(n)/n$ on each arm $i$, where $T_i(n)$ is the
number of the first $n$ rounds in which $\pi$ pulls arm $i$, has expected simple regret

$$
\mathbb{E}[r_n] = \frac{\mathbb{E}[R_n]}{n},
$$

where $r_n = \mu^* - \mu_{J_n} = \Delta_{J_n}$ is the simple regret of the arm $J_n$ recommended
after the first $n$ rounds, and $R_n = \sum_{t = 1}^{n} \Delta_{I_t}$ is the cumulative regret of
the history of the first $n$ rounds, with $I_t$ the arm pulled in round $t$. The expectation
$\mathbb{E}[r_n]$ is taken under the joint law of the history of the first $n$ rounds and the
recommendation, and $\mathbb{E}[R_n]$ under the canonical bandit model of $\pi$. No assumption on
the reward laws is needed; an arm whose reward law has no finite mean has mean $0$.

Source: [S. Bubeck, R. Munos and G. Stoltz, *Pure exploration in finitely-armed and
continuous-armed bandits* (Section 3, p. 6)][pure2011bubeck], which states it for rewards in
$[0, 1]$. -/
theorem integral_simpleRegret_pullFrequencyForecaster [NeZero k] (ν : StochasticBandit k)
    (π : Policy k) {n : ℕ} (hn : n ≠ 0) :
    ∫ x, simpleRegret ν x ∂forecastLaw ν (pullFrequencyForecaster π) n =
      (∫ h, cumulativeRegret ν h ∂canonicalLaw ν π n) / n := by
  rw [integral_simpleRegret_eq_integral_integral, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
  change ∑ j, (pullFrequencies n h).real {j} * (ν.maxMean - ν.mean j) = cumulativeRegret ν h / n
  simp_rw [pullFrequencies_real_singleton hn, pullCount_eq_sum, cumulativeRegret,
    div_mul_eq_mul_div, ← sum_div, Nat.cast_sum, sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun t _ ↦ ?_
  simp [ite_mul]

theorem integral_simpleRegret_pullFrequencyForecaster_eq_regret_div [NeZero k]
    {ν : StochasticBandit k} (hν : ν.HasFiniteMeans) (π : Policy k) {n : ℕ} (hn : n ≠ 0) :
    ∫ x, simpleRegret ν x ∂forecastLaw ν (pullFrequencyForecaster π) n = regret ν π n / n := by
  rw [integral_simpleRegret_pullFrequencyForecaster ν π hn, integral_cumulativeRegret hν]

end Cslib.MachineLearning.SimpleRegret
