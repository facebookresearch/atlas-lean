/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.CrossValidationVariance
import Mathlib.Tactic.NormNum

/-!
# Tests for the variance of K-fold cross-validation

* Under a Gaussian random-effects law with $K$ folds of $m$ errors each, the mean of the $n$
  errors has the variance $(v + w + u)/n + (m - 1)(v + w)/n + (n - m)v/n$.
* With $4$ errors in $2$ folds of $2$, this variance is $(v + w + u)/4 + (v + w)/4 + v/2$, and no
  function of the errors is an unbiased estimate of it for all random-effects laws.
* With no errors, the function $0$ is an unbiased estimate of the variance of the mean for every
  family of laws; for the empty family, every function is unbiased.

The first example assumes a map of the errors to $K$ folds with $m$ errors in each fold; every
other hypothesis is proved.
-/

open Finset MeasureTheory ProbabilityTheory MathlibExt.Probability.FiniteProbability
open MathlibExt.Probability.Statistics.EstimationRisk
open MathlibExt.Probability.CrossValidationVariance
open scoped NNReal

namespace MathlibExtTest.Probability.CrossValidationVariance

-- The variance of the mean under a random-effects law with folds of equal size.
example {n K m : ℕ} (fold : Fin n → Fin K) (hfold : ∀ k, #{i | fold i = k} = m) (c : ℝ)
    (v w u : ℝ≥0) :
    Var[fun x => sampleMean x; (randomEffectsLaw fold c v w u : Measure (Fin n → ℝ))] =
      (v + w + u : ℝ) / n + (m - 1) * (v + w : ℝ) / n + (n - m) * (v : ℝ) / n := by
  have h := variance_sampleMean_of_folds
    (μ := (randomEffectsLaw fold c v w u : Measure (Fin n → ℝ))) (fun i (x : Fin n → ℝ) => x i)
    fold hfold (memLp_randomEffectsLaw fold c v w u) _ _ _
    (covariance_randomEffectsLaw fold c v w u)
  exact h

-- Four errors in two folds of two.
private def twoFolds : Fin 4 → Fin 2 := fun i => ⟨i.val / 2, by omega⟩

-- Each of the two folds holds two errors.
private theorem card_twoFolds (k : Fin 2) : #{i | twoFolds i = k} = 2 := by
  fin_cases k <;> decide

-- The variance of the mean of the four errors.
example (c : ℝ) (v w u : ℝ≥0) :
    Var[fun x => sampleMean x; (randomEffectsLaw twoFolds c v w u : Measure (Fin 4 → ℝ))] =
      (v + w + u : ℝ) / 4 + (v + w : ℝ) / 4 + v / 2 := by
  have h := variance_sampleMean_of_folds
    (μ := (randomEffectsLaw twoFolds c v w u : Measure (Fin 4 → ℝ)))
    (fun i (x : Fin 4 → ℝ) => x i) twoFolds card_twoFolds
    (memLp_randomEffectsLaw twoFolds c v w u) _ _ _
    (covariance_randomEffectsLaw twoFolds c v w u)
  refine h.trans ?_
  push_cast
  ring

-- No unbiased estimate of the variance of the mean of the four errors.
example : ¬ ∃ f : (Fin 4 → ℝ) → ℝ, Measurable f ∧
    IsUnbiased f
      (fun θ : ℝ × ℝ≥0 × ℝ≥0 × ℝ≥0 => randomEffectsLaw twoFolds θ.1 θ.2.1 θ.2.2.1 θ.2.2.2)
      fun θ => Var[fun x => sampleMean x;
        (randomEffectsLaw twoFolds θ.1 θ.2.1 θ.2.2.1 θ.2.2.2 : Measure (Fin 4 → ℝ))] :=
  not_isUnbiased_variance_randomEffects (by norm_num) twoFolds

-- With no errors, the function `0` is unbiased for the variance of the mean: `n ≥ 1` is needed.
example {Θ : Type*} (P : Θ → ProbabilityMeasure (Fin 0 → ℝ)) :
    IsUnbiased (fun _ => 0) P fun θ => Var[fun x => sampleMean x; (P θ : Measure (Fin 0 → ℝ))] := by
  intro θ
  have h : (fun x : Fin 0 → ℝ => sampleMean x) = 0 := by
    funext x
    simp [sampleMean, MathlibExt.Probability.Causality.popMean]
  refine ⟨integrable_zero _ _ _, ?_⟩
  simp only [h, variance_zero]
  simp

-- For the empty family every function is unbiased: the family must be nonempty.
example (P : Empty → ProbabilityMeasure (Fin 1 → ℝ)) (f : (Fin 1 → ℝ) → ℝ) :
    IsUnbiased f P fun θ => Var[fun x => sampleMean x; (P θ : Measure (Fin 1 → ℝ))] :=
  fun θ => θ.elim

end MathlibExtTest.Probability.CrossValidationVariance
