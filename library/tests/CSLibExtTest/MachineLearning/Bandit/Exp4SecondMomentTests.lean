/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.Exp4SecondMoment

/-!
# Tests for the second moment of an Exp4 arm estimate

* With two arms drawn with probabilities $1/4$ and $3/4$ and rewards $1/2$ and $1$, the estimate
  of the first arm has second moment $(1/2)^2 / (1/4) = 1$, below $(1/2) / (1/4) = 2$.
* For Exp4 with three arms and two experts, at every history and for rewards in $[0, 1]$, the
  bound holds for every arm.

The second example assumes $\gamma \in (0, 1]$ and rewards in $[0, 1]$.
-/

namespace CSLibExtTest.MachineLearning.Bandit.Exp4SecondMoment

open Finset Cslib.MachineLearning.Bandit.Adversarial

/-- The second moment of the first arm's estimate is $1$, below $2$. -/
example : ∑ a, ![1 / 4, 3 / 4] a * importanceEstimate 0 ![1 / 2, 1] ![1 / 4, 3 / 4] a ^ 2 = 1 ∧
    (1 : ℝ) ≤ ![(1 : ℝ) / 2, 1] 0 / ![(1 : ℝ) / 4, 3 / 4] 0 := by
  refine ⟨?_, by norm_num⟩
  rw [sum_mul_importanceEstimate_sq (p := ![1 / 4, 3 / 4]) 0 (by norm_num)]
  norm_num

/-- For Exp4 with three arms and two experts, the bound holds at every history. -/
example (γ : Set.Ioc (0 : ℝ) 1) (ξ : ℕ → Fin 2 → PMF (Fin 3)) (t : ℕ) (h : Fin t → Fin 3 × ℝ)
    (x : Fin 3 → ℝ) (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (j : Fin 3) :
    ∑ a, (exp4 γ ξ t h a).toReal *
        importanceEstimate j x (fun b ↦ (exp4 γ ξ t h b).toReal) a ^ 2 ≤
      x j / (exp4 γ ξ t h j).toReal :=
  sum_mul_importanceEstimate_sq_le_exp4 γ ξ t h hx j

end CSLibExtTest.MachineLearning.Bandit.Exp4SecondMoment
