/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.ExponentiatedGradientRegression

/-!
# Tests for exponentiated gradient in online linear regression

* The weights start uniform.
* Two coordinates with $x_t = (1, -1)$, $y_t = 1$ and the comparator $u = (1, 0)$, whose square
  loss is $0$: the tuned bound gives a total square loss of at most $4 \log 2$.
-/

namespace CSLibExtTest.MachineLearning.ExponentiatedGradientRegression

open Finset Real Cslib.MachineLearning.ExponentiatedGradientRegression

example (η : ℝ) (x : ℕ → Fin 3 → ℝ) (y : ℕ → ℝ) (i : Fin 3) : weights η x y 0 i = 1 / 3 := by
  simp [weights]

private def x2 : ℕ → Fin 2 → ℝ := fun _ i => if i = 0 then 1 else -1

private def u2 : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0

-- The comparator predicts every label exactly, so the learner's total loss is at most `4 log 2`.
example (T : ℕ) :
    ∑ t ∈ range T, (prediction (1 / (2 * 1 ^ 2)) x2 (fun _ => 1) t - 1) ^ 2 ≤ 4 * log 2 := by
  have h := sum_sq_le_tuned (d := 2) (by norm_num) (R := 1) one_pos x2 (fun _ => 1) T
    (fun _ _ i => by fin_cases i <;> simp [x2]) u2
    (fun i => by fin_cases i <;> simp [u2]) (by simp [u2])
  have hu : ∀ t, (∑ i, u2 i * x2 t i) - 1 = 0 := fun t => by
    simp [u2, x2, Fin.sum_univ_two]
  simp only [hu] at h
  norm_num at h ⊢
  exact h

end CSLibExtTest.MachineLearning.ExponentiatedGradientRegression
