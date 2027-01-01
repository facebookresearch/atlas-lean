/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.SymmetricLossLabelNoise
import Mathlib.Tactic

/-! # Tests for uniform label noise and losses with a constant sum over the labels

With $K = 3$ labels and the absolute error between a probability vector and the label ($C = 4$):

* at the rate $1/2$ the noisy risk is $R/4 + W$, so the predictors are ranked as without noise;
* at the rate $2/3$ every predictor has the noisy risk $4W/3$.

With $K = 2$ labels and the absolute error, the rate $3/4$ is above the threshold $1/2$ and reverses
the order of the risks. The sum of the cross-entropy over three labels is $3 \log 3$ at the scores
$0, 0, 0$ and exceeds it at the scores $1, 0, 0$.

Every hypothesis of the theorems is proved for these examples. -/

namespace CSLibExtTest.MachineLearning.SymmetricLossLabelNoise

open Cslib.MachineLearning.SymmetricLossLabelNoise Cslib.MachineLearning.LogisticRegression
open Real

-- the absolute error between a probability vector on three labels and the label `k`
private noncomputable def absError (p : Convexity.StdSimplex ℝ (Fin 3)) (k : Fin 3) : ℝ :=
  ∑ j, |p.weights j - if j = k then 1 else 0|

private lemma sum_absError3 (p : Convexity.StdSimplex ℝ (Fin 3)) :
    ∑ k, absError p k = 2 * ((3 : ℕ) - 1) :=
  sum_absError p

/-- At the rate $1/2$, the noisy risk of the absolute error is $R/4 + W$. -/
example {X : Type} [Fintype X] (w : X → Fin 3 → ℝ) (f : X → Convexity.StdSimplex ℝ (Fin 3)) :
    noisyRisk (1 / 2) absError w f = risk absError w f / 4 + ∑ x, ∑ k, w x k := by
  rw [noisyRisk_eq (by norm_num) sum_absError3]
  push_cast
  ring

/-- At the rate $1/2$, the predictors are ranked by the noisy risk as without noise. -/
example {X : Type} [Fintype X] (w : X → Fin 3 → ℝ) (f g : X → Convexity.StdSimplex ℝ (Fin 3)) :
    noisyRisk (1 / 2) absError w f ≤ noisyRisk (1 / 2) absError w g ↔
      risk absError w f ≤ risk absError w g :=
  (noisyRisk_le_iff (by norm_num) sum_absError3 w f g).1 _ (by norm_num)

/-- At the rate $2/3$, every predictor has the noisy risk $4W/3$. -/
example {X : Type} [Fintype X] (w : X → Fin 3 → ℝ) (f : X → Convexity.StdSimplex ℝ (Fin 3)) :
    noisyRisk (2 / 3) absError w f = 4 * (∑ x, ∑ k, w x k) / 3 := by
  have h := (noisyRisk_le_iff (by norm_num) sum_absError3 w f f).2.2
  norm_num at h
  rw [h]

-- the absolute error between a probability vector on two labels and the label `k`
private noncomputable def absError2 (p : Convexity.StdSimplex ℝ (Fin 2)) (k : Fin 2) : ℝ :=
  ∑ j, |p.weights j - if j = k then 1 else 0|

/-- With two labels, the rate $3/4$ is above the threshold $1/2$ and reverses the order. -/
example {X : Type} [Fintype X] (w : X → Fin 2 → ℝ) (f g : X → Convexity.StdSimplex ℝ (Fin 2)) :
    noisyRisk (3 / 4) absError2 w f ≤ noisyRisk (3 / 4) absError2 w g ↔
      risk absError2 w g ≤ risk absError2 w f :=
  (noisyRisk_le_iff (le_refl 2) (fun p => sum_absError p) w f g).2.1 _ (by norm_num)

/-- At the scores $0, 0, 0$ the sum of the cross-entropy over the labels is $3 \log 3$. -/
example : ∑ y, crossEntropy y (fun _ : Fin 3 => (0 : ℝ)) = 3 * log 3 := by
  have h := (le_sum_crossEntropy (fun _ : Fin 3 => (0 : ℝ))).2.2 (fun _ _ => rfl)
  norm_num at h
  exact h

/-- For the scores $1, 0, 0$, the sum of the cross-entropy over the labels exceeds $3 \log 3$. -/
example : 3 * log 3 < ∑ y, crossEntropy y ![(1 : ℝ), 0, 0] := by
  have h := le_sum_crossEntropy ![(1 : ℝ), 0, 0]
  norm_num at h
  refine lt_of_le_of_ne h.1 fun he => ?_
  have := (h.2.1 he.symm) 0 1
  norm_num at this

end CSLibExtTest.MachineLearning.SymmetricLossLabelNoise
