/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.ExpConcaveAggregation
import Mathlib.Tactic

/-!
# Tests for the aggregating algorithm with a prior and the averaged prediction

* With the prior $1/2, 1/4, 1/4$ on $3$ experts, a forecaster that meets the condition of the
  aggregating algorithm pays at most $\log(2)/\eta$ more than the first expert.
* With one expert the averaged prediction is the expert's prediction.
* With $2$ experts and the square loss on $[0, 1]$, after any number of rounds the forecaster has
  paid at most $2 \log 2$ more than each expert.
* With $2$ experts and the log loss, at most $\log 2$ more.

The first example assumes the condition of the aggregating algorithm, the third predictions and
outcomes in $[0, 1]$, and the last predictions in $(0, 1)$.
-/

namespace CSLibExtTest.MachineLearning.ExpConcaveAggregation

open CSLibExt.MachineLearning.ExpConcaveAggregation

/-- With the prior $1/2, 1/4, 1/4$ on $3$ experts, a forecaster that meets the condition of the
aggregating algorithm pays at most $\log(2)/\eta$ more than the first expert. -/
example {Γ : Type*} {η : ℝ} (hη : 0 < η) {ℓ : ℕ → Γ → ℝ} {f : ℕ → Fin 3 → Γ} {g : ℕ → Γ}
    (hg : ∀ t, ℓ t (g t) ≤ -(Real.log (∑ i, weight ![1 / 2, 1 / 4, 1 / 4] η ℓ f t i *
      Real.exp (-(η * ℓ t (f t i)))) / η)) (T : ℕ) :
    ∑ t ∈ Finset.range T, ℓ t (g t) ≤ cumLoss ℓ f T 0 + Real.log 2 / η := by
  have h := sum_loss_le_add_log (ρ := ![1 / 2, 1 / 4, 1 / 4])
    (fun i => by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num) hη hg T 0
  norm_num at h
  exact h

/-- With one expert the averaged prediction is the expert's prediction. -/
example (η : ℝ) (ℓ : ℕ → ℝ → ℝ) (f : ℕ → Fin 1 → ℝ) (t : ℕ) :
    prediction η ℓ f t = f t 0 := by
  simp [prediction, weight]

/-- With $2$ experts and the square loss on $[0, 1]$, after any number of rounds the forecaster has
paid at most $2 \log 2$ more than each expert. -/
example {g : ℕ → Fin 2 → ℝ} {y : ℕ → ℝ} (hg : ∀ t i, g t i ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ t, y t ∈ Set.Icc (0 : ℝ) 1) (T : ℕ) (i : Fin 2) :
    ∑ t ∈ Finset.range T, (prediction (1 / 2) (fun t z => (z - y t) ^ 2) g t - y t) ^ 2 ≤
      ∑ t ∈ Finset.range T, (g t i - y t) ^ 2 + 2 * Real.log 2 := by
  simpa using sum_sq_le hg hy T i

/-- With $2$ experts and the log loss, the forecaster has paid at most $\log 2$ more than each
expert. -/
example {g : ℕ → Fin 2 → ℝ} {b : ℕ → Bool} (hg : ∀ t i, g t i ∈ Set.Ioo (0 : ℝ) 1) (T : ℕ)
    (i : Fin 2) :
    ∑ t ∈ Finset.range T, logLoss (b t) (prediction 1 (fun t => logLoss (b t)) g t) ≤
      ∑ t ∈ Finset.range T, logLoss (b t) (g t i) + Real.log 2 := by
  simpa using sum_logLoss_le (b := b) hg T i

end CSLibExtTest.MachineLearning.ExpConcaveAggregation
