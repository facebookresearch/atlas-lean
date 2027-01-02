/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LabelEfficientHedge

/-!
# Tests for label-efficient exponential weights

* One round: the forecaster plays the uniform distribution, whatever the queries.
* Every round queried (`ε = 1`): the bound reads `log n / η + η T / 2`, the second-order Hedge
  bound with every second moment at most `1`.
* Each round queried with probability `1 / 2`: `T / 2` queries on average, and the tuned rate
  `η = √(log n / T)` gives the expected regret bound `2 √(T log n)`.
-/

open Finset MeasureTheory ProbabilityTheory unitInterval Real Cslib.MachineLearning.Hedge

namespace CSLibExtTest.LabelEfficientHedge

-- One round: the loss is the average of the experts' losses.
example {n : ℕ} (η ε : ℝ) (ℓ : Fin 1 → Fin n → ℝ) (z : Fin 1 → Bool) :
    labelEfficientLoss η ε ℓ z = (∑ j, ℓ 0 j) / n := by
  simp [labelEfficientLoss, roundLoss, weights, total]

-- Every round queried.
example {n T : ℕ} (ℓ : Fin T → Fin n → ℝ) (hℓ : ∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) (i : Fin n)
    {η : ℝ} (hη : 0 < η) :
    ∫ z, labelEfficientLoss η 1 ℓ z ∂(Measure.pi fun _ => bernoulliMeasure true false 1) ≤
      ∑ t, ℓ t i + log n / η + η * T / 2 := by
  simpa using (integral_labelEfficientLoss_le (ε := 1) (by simp) ℓ hℓ i).1 hη

/-- The query probability `1 / 2`. -/
noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

-- Each round queried with probability `1 / 2`.
example {n T : ℕ} (ℓ : Fin T → Fin n → ℝ) (hℓ : ∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) (i : Fin n)
    (hn : 1 < n) (hT : 0 < T) :
    ∫ z, (#{t : Fin T | z t = true} : ℝ) ∂(Measure.pi fun _ => bernoulliMeasure true false half) =
        T / 2 ∧
      ∫ z, labelEfficientLoss (√(log n / T)) (1 / 2) ℓ z
          ∂(Measure.pi fun _ => bernoulliMeasure true false half) - ∑ t, ℓ t i ≤
        2 * √(T * log n) := by
  obtain ⟨-, h2, h3⟩ := integral_labelEfficientLoss_le (ε := half) (by norm_num [half]) ℓ hℓ i
  have hc : ((half : I) : ℝ) = 1 / 2 := rfl
  rw [hc] at h2 h3
  refine ⟨by rw [h2]; ring, ?_⟩
  have h := h3 hn hT
  rwa [show 2 * (1 / 2 : ℝ) * log n / T = log n / T by ring,
    show 2 * (T : ℝ) * log n / (1 / 2) = 2 ^ 2 * (T * log n) by ring, sqrt_mul (by norm_num),
    sqrt_sq (by norm_num)] at h

end CSLibExtTest.LabelEfficientHedge
