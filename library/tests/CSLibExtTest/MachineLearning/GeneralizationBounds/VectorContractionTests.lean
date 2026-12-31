/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.GeneralizationBounds.VectorContraction
import MathlibExt.Probability.WeightedRademacherFirstMoment

/-!
# Tests for the vector contraction of Rademacher averages

* With one coordinate per term and the absolute value as contraction, on $\Theta = \mathbb{R}$
  with $a_l(\theta) = \theta$, the contraction holds for every $n$.
* The expectation of a constant under the product Rademacher distribution is its average.

Every hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.VectorContractionTests

open MeasureTheory CSLibExt.MachineLearning.GeneralizationBounds
open MathlibExt.Analysis.RademacherEnfloTypeWanted.RademacherEnfloType

-- The absolute value of the first coordinate is `1`-Lipschitz for the Euclidean norm.
private theorem abs_lipschitz (u v : Fin 1 → ℝ) :
    |abs (u 0) - abs (v 0)| ≤ √(∑ j, (u j - v j) ^ 2) := by
  rw [Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
  exact abs_abs_sub_abs_le_abs_sub _ _

/-- The contraction of $|\theta|$ by independent signs, against $\sqrt{2}$ times the signs. -/
example (n : ℕ) :
    ((((2 : ℝ) ^ n)⁻¹ : ℝ) : EReal) * ∑ ε : Fin n → ({-1, 1} : Set ℤ),
        ⨆ θ : ℝ, ((0 + ∑ l, signReal (ε l) * |(fun _ : Fin 1 ↦ θ) 0| : ℝ) : EReal) ≤
      ((((2 : ℝ) ^ (n * 1))⁻¹ : ℝ) : EReal) * ∑ σ : Fin n → Fin 1 → ({-1, 1} : Set ℤ),
        ⨆ θ : ℝ, ((0 + √2 * ∑ l, ∑ j, signReal (σ l j) * (fun _ : Fin 1 ↦ θ) j : ℝ) : EReal) :=
  vector_contraction (fun _ ↦ 0) (fun _ θ _ ↦ θ) (fun _ u ↦ |u 0|) fun _ ↦ abs_lipschitz

/-- The expectation of the constant $1$ under the product Rademacher distribution. -/
example (k : ℕ) :
    ∫ _ε, (1 : ℝ) ∂rademacherProductDistribution (Fin k) =
      (∑ _ε : Fin k → ({-1, 1} : Set ℤ), (1 : ℝ)) / 2 ^ k :=
  MathlibExt.Probability.WeightedRademacherFirstMoment.integral_eq_sum_div _ fun _ ↦ zero_le_one

end CSLibExtTest.MachineLearning.VectorContractionTests
