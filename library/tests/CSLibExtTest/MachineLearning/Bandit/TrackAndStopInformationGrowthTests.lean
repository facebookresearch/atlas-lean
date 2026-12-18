/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.TrackAndStopInformationGrowth

/-!
# Growth of the Bernoulli pair statistic: examples

Both neighbourhood statements are applied to a separated two-arm instance with success
probabilities `3/4` and `1/4`: near its optimal proportions every pair statistic of the best arm
is positive, and it exceeds `t / (2 T*)`.
-/

public section

open Cslib.MachineLearning.Bandit Cslib.MachineLearning.Bandit.TrackAndStop

namespace CSLibExtTest.MachineLearning.Bandit.TrackAndStopInformationGrowthTests

-- A concrete separated two-arm instance.
noncomputable def exampleInstance : BernoulliIdentificationInstance 2 where
  prob := ![⟨3/4, by constructor <;> norm_num⟩, ⟨1/4, by constructor <;> norm_num⟩]
  interior a := by fin_cases a <;> norm_num
  best := 0
  uniqueBest a h := by fin_cases a <;> norm_num at *

-- The reciprocal characteristic time of the instance is positive.
theorem inv_characteristicTime_pos : 0 < exampleInstance.characteristicTime.toReal⁻¹ :=
  inv_pos.2 (ENNReal.toReal_pos exampleInstance.characteristicTime_pos.ne'
    exampleInstance.characteristicTime_ne_top)

-- The general statement at the optimal proportions with `r = 0`: positive pair statistics.
example : ∃ η > 0, ∀ (s f : Fin 2 → ℕ) (t : ℕ),
    (∀ a, |(empiricalMean (s a) (f a) : ℝ) - exampleInstance.prob a| < η) →
    (∀ a, |((s a + f a : ℕ) : ℝ) / t - (exampleInstance.optimalAllocation a).toReal| < η) →
    ∀ b, b ≠ exampleInstance.best → (t : ℝ) * 0 <
      pairStatistic (s exampleInstance.best) (f exampleInstance.best) (s b) (f b) := by
  refine exists_pos_lt_pairStatistic exampleInstance exampleInstance.optimalAllocation
    exampleInstance.optimalAllocation_pos ?_
  have h := inv_characteristicTime_pos
  rwa [exampleInstance.characteristicTime_eq_inv_allocationRate_optimalAllocation,
    ENNReal.toReal_inv, inv_inv] at h

-- The optimal-proportion statement with half the reciprocal characteristic time.
example : ∃ η > 0, ∀ (s f : Fin 2 → ℕ) (t : ℕ),
    (∀ a, |(empiricalMean (s a) (f a) : ℝ) - exampleInstance.prob a| < η) →
    (∀ a, |((s a + f a : ℕ) : ℝ) / t - (exampleInstance.optimalAllocation a).toReal| < η) →
    ∀ b, b ≠ exampleInstance.best → (t : ℝ) * (exampleInstance.characteristicTime.toReal⁻¹ / 2) <
      pairStatistic (s exampleInstance.best) (f exampleInstance.best) (s b) (f b) :=
  exists_pos_lt_pairStatistic_optimalAllocation exampleInstance
    (half_lt_self inv_characteristicTime_pos)

end CSLibExtTest.MachineLearning.Bandit.TrackAndStopInformationGrowthTests
