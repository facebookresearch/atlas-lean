/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.DecisionMaking.StructuredObservations

/-!
# Tests for `CSLibExt.MachineLearning.DecisionMaking.StructuredObservations`

A two-armed Bernoulli bandit with success probabilities `1/4` and `3/4`, as a model with no
observations: its mean rewards are `1/4` and `3/4`, it has bounded means, arm `1` is optimal, and
the learner that always plays arm `0` has regret `T / 2` over `T` rounds.
-/

@[expose] public section

namespace CSLibExtTest.MachineLearning.DecisionMaking.StructuredObservations

open MeasureTheory ProbabilityTheory Cslib.MachineLearning Cslib.MachineLearning.DecisionMaking

/-- The success probabilities of the two arms. -/
noncomputable def q : Fin 2 → ℝ := ![1 / 4, 3 / 4]

theorem q_mem (i : Fin 2) : 0 ≤ q i ∧ q i ≤ 1 := by
  fin_cases i <;> norm_num [q]

/-- The Bernoulli law with success probability `q i`, on `ℝ`. -/
noncomputable def bern (i : Fin 2) : Measure ℝ :=
  ENNReal.ofReal (q i) • Measure.dirac 1 + ENNReal.ofReal (1 - q i) • Measure.dirac 0

instance (i : Fin 2) : IsProbabilityMeasure (bern i) := by
  constructor
  simp only [bern, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (q_mem i).1 (sub_nonneg.2 (q_mem i).2)]
  simp

/-- The two-armed Bernoulli bandit. -/
noncomputable def ν : Bandit.StochasticBandit 2 where
  law := bern
  isProbabilityMeasure_law := inferInstance

/-- It is a model with decisions the two arms and no observations. -/
noncomputable abbrev M : Model (Fin 2) Unit := ofBandit ν

theorem mean_bern (i : Fin 2) : ∫ x, x ∂bern i = q i := by
  have h1 : Integrable (fun x : ℝ => x) (ENNReal.ofReal (q i) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h0 : Integrable (fun x : ℝ => x) (ENNReal.ofReal (1 - q i) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [bern, integral_add_measure h1 h0, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (q_mem i).1]
  simp

theorem meanReward_M (i : Fin 2) : M.meanReward i = q i := by
  rw [meanReward_ofBandit]
  exact mean_bern i

-- The mean rewards lie in `[0, 1]`, and each reward is integrable.
theorem hasBoundedMeans_M : M.HasBoundedMeans := fun i => by
  refine ⟨?_, by rw [meanReward_M]; exact q_mem i⟩
  have hb : Integrable (fun x : ℝ => x) (bern i) := by
    refine Integrable.add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp))
  simp only [M, ofBandit, Kernel.map_apply _ (by fun_prop : Measurable fun x : ℝ => (x, ())),
    Bandit.StochasticBandit.armKernel_apply]
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  exact hb

-- Arm `1` is optimal.
theorem isOptimalDecision_one : M.IsOptimalDecision 1 := fun i => by
  rw [meanReward_M, meanReward_M]
  fin_cases i <;> norm_num [q]

/-- The learner that plays arm `0` at every round. -/
noncomputable def alwaysZero : Learner (Fin 2) Unit where
  kernel _ := Kernel.const _ (Measure.dirac 0)
  isMarkovKernel_kernel _ := inferInstance

-- Its regret over `T` rounds is `T (3/4 - 1/4) = T / 2`.
example (T : ℕ) : regret M alwaysZero T = T / 2 := by
  rw [regret_const M 0 alwaysZero (fun _ => rfl) T, M.iSup_meanReward_eq isOptimalDecision_one,
    meanReward_M, meanReward_M]
  norm_num [q]
  ring

end CSLibExtTest.MachineLearning.DecisionMaking.StructuredObservations
