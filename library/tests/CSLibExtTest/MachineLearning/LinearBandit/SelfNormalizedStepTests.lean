/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.LinearBandit.SelfNormalizedStep
import Mathlib.Algebra.Order.Star.Real

/-!
# Tests for one step of the norm of a noise sum in the inverse Gram matrix

* With $V$ the identity matrix, the second bound is the Cauchy–Schwarz inequality
  $|X \cdot S| \le \sqrt{X \cdot X} \sqrt{S \cdot S}$ for the dot product.
* In dimension $1$ with $V = 1$, $X = S = 1$ and $e = 1$: the quadratic form of $S + eX = 2$ in
  $(1 + 1)^{-1}$ is $2$ by the identity, and the bound $q + 2eu/(1 + w) + e^2 \min\{1, w\}$ is $3$.

Every hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.LinearBandit.SelfNormalizedStepTests

open Cslib.MachineLearning.LinearBandit
open scoped Matrix

/-- With $V$ the identity, the second bound is the Cauchy–Schwarz inequality. -/
example (X S : Fin 3 → ℝ) : |X ⬝ᵥ S| ≤ √(X ⬝ᵥ X) * √(S ⬝ᵥ S) := by
  simpa using (quadratic_add_vecMulVec_le Matrix.PosDef.one X S 0).2

/-- Dimension $1$, $V = 1$, $X = S = 1$, $e = 1$: the exact value $2$. -/
example : (![1] + (1 : ℝ) • ![1] : Fin 1 → ℝ) ⬝ᵥ
    (((1 : Matrix (Fin 1) (Fin 1) ℝ) + Matrix.vecMulVec ![1] ![1])⁻¹ *ᵥ
      (![1] + (1 : ℝ) • ![1])) = 2 := by
  rw [quadratic_add_vecMulVec Matrix.PosDef.one]
  norm_num

/-- Dimension $1$, $V = 1$, $X = S = 1$, $e = 1$: the bound $3$. -/
example : (![1] + (1 : ℝ) • ![1] : Fin 1 → ℝ) ⬝ᵥ
    (((1 : Matrix (Fin 1) (Fin 1) ℝ) + Matrix.vecMulVec ![1] ![1])⁻¹ *ᵥ
      (![1] + (1 : ℝ) • ![1])) ≤ 3 := by
  refine ((quadratic_add_vecMulVec_le Matrix.PosDef.one ![1] ![1] 1).1).trans (le_of_eq ?_)
  norm_num

end CSLibExtTest.MachineLearning.LinearBandit.SelfNormalizedStepTests
