/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Mixup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for mixup with the squared loss

Two examples on the real line, with the inputs $1$ and $2$ and the labels $1$ and $1$, and the
mixing weight $\lambda = 1/2$ with weight $2/3$ and $\lambda \in \{0, 1\}$ with weight $1/6$ each:

* the coefficient of mixup is $s = 1/3$;
* through the origin, the least squares slope is $3/5$ and the mixup slope is $18/29$;
* with an intercept, the constant predictor $1$ has the least mixup loss among the affine
  predictors.

Every hypothesis of the theorems is proved for these examples.
-/

namespace CSLibExtTest.MachineLearning.Mixup

open Finset Cslib.MachineLearning.Mixup
open scoped BigOperators

-- the inputs and the labels
private noncomputable def x : Fin 2 → ℝ := ![1, 2]
private noncomputable def y : Fin 2 → ℝ := fun _ => 1

-- the law of the mixing weight
private noncomputable def w : Fin 3 → ℝ := ![1 / 6, 2 / 3, 1 / 6]
private noncomputable def lam : Fin 3 → ℝ := ![0, 1 / 2, 1]

private lemma hw0 : ∀ j, 0 ≤ w j := fun j => by fin_cases j <;> norm_num [w]
private lemma hw1 : ∑ j, w j = 1 := by norm_num [w, Fin.sum_univ_three]

-- the means over the two examples
private lemma expect_two (r : Fin 2 → ℝ) : 𝔼 k, r k = (r 0 + r 1) / 2 := by
  rw [Finset.expect_eq_sum_div_card, Fin.sum_univ_two, card_univ, Fintype.card_fin]
  norm_num

/-- The coefficient of mixup is $s = 1/3$. -/
example : 2 * ∑ j, w j * (lam j * (1 - lam j)) = 1 / 3 := by
  norm_num [w, lam, Fin.sum_univ_three]

/-- Through the origin, the least squares slope is $3/5$ and the mixup slope is $18/29$: among the
predictors $z \mapsto a z$, the slope $3/5$ has the least mean squared residual and the slope
$18/29$ the least mixup loss. -/
example : (∀ a : ℝ, 𝔼 k, ((3 / 5) * x k - y k) ^ 2 ≤ 𝔼 k, (a * x k - y k) ^ 2) ∧
    ∀ a : ℝ,
      mixupLoss w lam x y (fun z => (18 / 29) * z) ≤ mixupLoss w lam x y (fun z => a * z) := by
  have hlin : ∀ c : ℝ, ∀ u v t : ℝ, c * (t • u + (1 - t) • v) = t * (c * u) + (1 - t) * (c * v) :=
    fun c u v t => by simp only [smul_eq_mul]; ring
  refine ⟨fun a => ?_, fun a => ?_⟩
  · simp only [expect_two, x, y]
    norm_num
    nlinarith [sq_nonneg (a - 3 / 5)]
  · rw [mixupLoss_eq hw1 lam x y (hlin _), mixupLoss_eq hw1 lam x y (hlin _)]
    simp only [expect_two, x, y]
    norm_num [w, lam, Fin.sum_univ_three]
    nlinarith [sq_nonneg (a - 18 / 29)]

/-- With an intercept, the constant predictor $1$ has the least mixup loss among the affine
predictors $z \mapsto a z + b$. -/
example : ∀ g ∈ {g : ℝ → ℝ | ∃ a b : ℝ, g = fun z => a * z + b},
    mixupLoss w lam x y (fun _ => 1) ≤ mixupLoss w lam x y g := by
  have hF : ∀ g ∈ {g : ℝ → ℝ | ∃ a b : ℝ, g = fun z => a * z + b}, ∀ u v t : ℝ,
      g (t • u + (1 - t) • v) = t * g u + (1 - t) * g v := by
    rintro g ⟨a, b, rfl⟩ u v t
    simp only [smul_eq_mul]
    ring
  have hc : ∀ g ∈ {g : ℝ → ℝ | ∃ a b : ℝ, g = fun z => a * z + b}, ∀ c : ℝ,
      (fun z => g z + c) ∈ {g : ℝ → ℝ | ∃ a b : ℝ, g = fun z => a * z + b} := by
    rintro g ⟨a, b, rfl⟩ c
    exact ⟨a, b + c, by funext z; ring⟩
  refine (isMin_mixupLoss_iff hw0 hw1 lam x y hF hc ⟨0, 1, by funext z; ring⟩).2 fun g _ => ?_
  have h0 : 𝔼 k, ((fun _ : ℝ => (1 : ℝ)) (x k) - y k) ^ 2 = 0 := by simp [y]
  rw [h0]
  exact Finset.expect_nonneg fun k _ => sq_nonneg _

end CSLibExtTest.MachineLearning.Mixup
