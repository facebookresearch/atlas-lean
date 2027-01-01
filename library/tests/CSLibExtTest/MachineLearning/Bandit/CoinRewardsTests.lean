/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.CoinRewards

/-!
# Tests for tossing a coin for each reward

Binary rewards: on a Bernoulli bandit the policy with coins plays its arms with the law of the arms
of the policy. Sure rewards $1/2$ and $3/5$: the Bernoulli bandit of the clipped means has the means
$1/2$ and $3/5$, and the policy with coins has the regret of the policy on it. The example for
$n = 2$ and $n = 12$, with exact regrets. A policy that ignores the rewards: the theorems on the law
of the arms and on the regret for it. The minimax regrets over three rounds with two arms, and the
degenerate case of zero rounds, where the supremum is $0$. Bernoulli Thompson sampling with coins on
bandits with rewards in $[0, 1]$.
-/

namespace CSLibExtTest.MachineLearning.Bandit.CoinRewards

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit
open Cslib.MachineLearning.Bandit.CoinRewards

/-- Binary rewards: on the Bernoulli bandit with two arms that pay $1$ with probabilities $1/4$ and
$1/2$, for every policy and horizon, the policy with coins plays its arms with the law of the arms
of the policy. -/
example (π : Policy 2) (n : ℕ) :
    (canonicalLaw (bernoulliEnvironment fun i =>
        ((![⟨1 / 4, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩] i :
          unitInterval) : ℝ)) (coinPolicy π) n).map (fun h s => (h s).1) =
      (canonicalLaw (bernoulliEnvironment fun i =>
        ((![⟨1 / 4, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩] i :
          unitInterval) : ℝ)) π n).map (fun h s => (h s).1) :=
  binary_rewards _ π n

/-- The bandit with the sure rewards $1/2$ and $3/5$ has its rewards in $[0, 1]$. -/
theorem sureBandit_unit : IsUnitBandit sureBandit := fun i => by
  change ∀ᵐ x ∂Measure.dirac (![1 / 2, 3 / 5] i), x ∈ Set.Icc (0 : ℝ) 1
  rw [ae_dirac_iff (p := fun x : ℝ => x ∈ Set.Icc (0 : ℝ) 1) measurableSet_Icc]
  fin_cases i <;> norm_num

/-- Sure rewards: the Bernoulli bandit of the clipped means of the sure rewards $1/2$ and $3/5$ has
the means $1/2$ and $3/5$, and for every policy and horizon the policy with coins has the regret of
the policy on it. -/
example (π : Policy 2) (n : ℕ) :
    (coinBandit sureBandit).mean 0 = 1 / 2 ∧ (coinBandit sureBandit).mean 1 = 3 / 5 ∧
      regret sureBandit (coinPolicy π) n = regret (coinBandit sureBandit) π n := by
  obtain ⟨hmean, -, hreg⟩ := same_regret sureBandit_unit π n
  refine ⟨?_, ?_, hreg⟩
  · rw [hmean 0]
    change ∫ x, x ∂Measure.dirac (![1 / 2, 3 / 5] 0) = _
    simp
  · rw [hmean 1]
    change ∫ x, x ∂Measure.dirac (![1 / 2, 3 / 5] 1) = _
    simp

/-- The example for $n = 2$: the regrets with and without coins are both $1/10$. -/
example : regret sureBandit tryBoth 2 = 1 / 10 ∧
    regret sureBandit (coinPolicy tryBoth) 2 = 1 / 10 := by
  obtain ⟨h1, h2⟩ := what_coins_lose (n := 2) le_rfl
  refine ⟨h1, ?_⟩
  rw [h2]
  norm_num

/-- The example for $n = 12$: the regret is $1/10$ without coins and
$\frac{1}{10}(1 + 10 \cdot \frac{7}{10}) = \frac45$ with coins. -/
example : regret sureBandit tryBoth 12 = 1 / 10 ∧
    regret sureBandit (coinPolicy tryBoth) 12 = 4 / 5 := by
  obtain ⟨h1, h2⟩ := what_coins_lose (n := 12) (by norm_num)
  refine ⟨h1, ?_⟩
  rw [h2]
  norm_num

/-- A policy that ignores the rewards: it plays the first of two arms in every round. -/
noncomputable def alwaysFirst : Policy 2 where
  kernel _ := Kernel.const _ (Measure.dirac 0)
  isMarkovKernel_kernel _ := inferInstance

/-- For the policy that plays the first arm in every round, on the two sure arms and for every
horizon, the policy with coins plays its arms with the law of the arms of the policy on the
Bernoulli bandit of the clipped means, and it has the same regret. -/
example (n : ℕ) :
    (canonicalLaw sureBandit (coinPolicy alwaysFirst) n).map (fun h s => (h s).1) =
        (canonicalLaw (coinBandit sureBandit) alwaysFirst n).map (fun h s => (h s).1) ∧
      regret sureBandit (coinPolicy alwaysFirst) n =
        regret (coinBandit sureBandit) alwaysFirst n :=
  ⟨same_arms sureBandit alwaysFirst n, (same_regret sureBandit_unit alwaysFirst n).2.2⟩

/-- The minimax regrets over three rounds with two arms are equal for bandits with rewards in
$[0, 1]$ and for Bernoulli bandits. -/
example :
    (⨅ π : Policy 2, ⨆ ν : {ν : StochasticBandit 2 // IsUnitBandit ν}, regret ν.1 π 3) =
      ⨅ π : Policy 2, ⨆ q : Fin 2 → unitInterval,
        regret (bernoulliEnvironment fun i => (q i : ℝ)) π 3 :=
  (equal_suprema 3).2

/-- Zero rounds: for every policy on two arms, the supremum of the regret of its policy with coins
over bandits with rewards in $[0, 1]$ is $0$. -/
example (π : Policy 2) :
    (⨆ ν : {ν : StochasticBandit 2 // IsUnitBandit ν}, regret ν.1 (coinPolicy π) 0) = 0 := by
  rw [(equal_suprema 0).1 π]
  simp [regret]

/-- Bernoulli Thompson sampling with coins: on every bandit with two arms and rewards in $[0, 1]$
and for every horizon, its regret is the regret of Bernoulli Thompson sampling on the Bernoulli
bandit with the same means. -/
example (ν : StochasticBandit 2) (hν : IsUnitBandit ν) (n : ℕ) :
    regret ν (coinPolicy thompsonSampling) n = regret (coinBandit ν) thompsonSampling n :=
  (same_regret hν thompsonSampling n).2.2

end CSLibExtTest.MachineLearning.Bandit.CoinRewards
