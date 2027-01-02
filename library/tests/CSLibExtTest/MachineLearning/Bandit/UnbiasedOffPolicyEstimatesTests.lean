/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.UnbiasedOffPolicyEstimates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Tests for unbiased estimates from one logged action

The examples take two actions. With the behavior $(1/2, 1/2)$ and the target $(1, 0)$, the estimate
$2x + 1$ after action $0$ and $-1$ after action $1$ is unbiased for every reward function, and so is
importance weighting, also in the sense of `EstimationRisk.IsUnbiased`. With the behavior $(1, 0)$
and the target $(1/2, 1/2)$, no estimator is. No example assumes a hypothesis.
-/

namespace Cslib.MachineLearning.Bandit.UnbiasedOffPolicyEstimates

/-- Importance weighting plus the control variate $(1, -1)$ is unbiased for every reward
function. -/
example : IsUnbiased ![1 / 2, 1 / 2] ![1, 0] (fun a x => if a = 0 then 2 * x + 1 else -1) := by
  intro r
  simp [Fin.sum_univ_two]
  ring

/-- Importance weighting is unbiased for every reward function when the behavior covers the
target. -/
example : IsUnbiased ![1 / 2, 1 / 2] ![1, 0] (importanceWeighting ![1 / 2, 1 / 2] ![1, 0]) :=
  isUnbiased_importanceWeighting_iff.2 fun a ha => by fin_cases a <;> simp_all

/-- No estimator is unbiased for every reward function when the behavior never plays an action
that the target plays. -/
example (g : Fin 2 → ℝ → ℝ) : ¬ IsUnbiased ![1, 0] ![1 / 2, 1 / 2] g :=
  not_isUnbiased (a := 1) (by simp) (by norm_num) g

-- The behavior $(1/2, 1/2)$ is nonnegative.
private theorem half_nonneg : ∀ a, 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) a := by
  intro a; fin_cases a <;> norm_num

-- The behavior $(1/2, 1/2)$ has total $1$.
private theorem half_sum : ∑ a, (![1 / 2, 1 / 2] : Fin 2 → ℝ) a = 1 := by
  simp [Fin.sum_univ_two]; norm_num

/-- Importance weighting is unbiased in the sense of `EstimationRisk.IsUnbiased` for the laws of
the logged pair under the behavior $(1/2, 1/2)$. -/
example : MathlibExt.Probability.Statistics.EstimationRisk.IsUnbiased
    (fun p : Fin 2 × ℝ => importanceWeighting ![1 / 2, 1 / 2] ![1, 0] p.1 p.2)
    (logLaw half_nonneg half_sum) (fun r => ∑ a, (![1, 0] : Fin 2 → ℝ) a * r a) :=
  (isUnbiased_iff_estimationRisk half_nonneg half_sum _).1
    (isUnbiased_importanceWeighting_iff.2 fun a ha => by fin_cases a <;> simp_all)

end Cslib.MachineLearning.Bandit.UnbiasedOffPolicyEstimates
