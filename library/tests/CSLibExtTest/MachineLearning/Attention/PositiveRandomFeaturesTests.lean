/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Attention.PositiveRandomFeatures

/-!
# Tests for positive random features

* For a query $q$ with $\|q\| = 2$ and the key $-q$, the trigonometric estimate has variance
  $e^8(1 - e^{-16})^2/2$, more than $1000$, and the positive estimate has variance $0$.

The examples assume a finite-dimensional real inner product space $E$ with its Borel sets and a
vector $q$ of $E$ with $\|q\| = 2$.
-/

namespace CSLibExtTest.MachineLearning.Attention.PositiveRandomFeatures

open Real ProbabilityTheory Cslib.MachineLearning.Attention.PositiveRandomFeatures

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For a query $q$ with $\|q\| = 2$ and the key $-q$, the trigonometric estimate has variance
$e^8(1 - e^{-16})^2/2$. -/
example {q : E} (hq : ‖q‖ = 2) :
    Var[trigEstimate q (-q); stdGaussian E] = exp 8 * (1 - exp (-16)) ^ 2 / 2 := by
  rw [variance_trigEstimate, norm_neg, sub_neg_eq_add, ← two_smul ℝ q, norm_smul, hq]
  norm_num

/-- For a query $q$ with $\|q\| = 2$ and the key $-q$, the trigonometric estimate has variance
more than $1000$, and the positive estimate has variance $0$. -/
example {q : E} (hq : ‖q‖ = 2) :
    1000 < Var[trigEstimate q (-q); stdGaussian E] ∧
      Var[fun w => posFeature w q * posFeature w (-q); stdGaussian E] = 0 := by
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  refine ⟨?_, (opposite_keys hq0).1⟩
  rw [variance_trigEstimate, norm_neg, sub_neg_eq_add, ← two_smul ℝ q, norm_smul, hq]
  norm_num
  -- `e^8 > 2364` from `e^{1/2} ≥ 1.625`, and `e^{-16} ≤ 1/145` from `e^{16} ≥ 145`
  have h8 : (2364 : ℝ) < exp 8 := by
    have h1 : (1.625 : ℝ) ≤ exp (1 / 2) := by
      have := quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      norm_num at this ⊢; linarith
    have : exp 8 = exp (1 / 2) ^ 16 := by rw [← exp_nat_mul]; norm_num
    rw [this]
    calc (2364 : ℝ) < 1.625 ^ 16 := by norm_num
      _ ≤ exp (1 / 2) ^ 16 := pow_le_pow_left₀ (by norm_num) h1 16
  have h16 : exp (-16) ≤ 1 / 145 := by
    have := quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)
    rw [exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by norm_num at this; linarith)
  have hsq : (144 / 145 : ℝ) ^ 2 ≤ (1 - exp (-16)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  nlinarith

end CSLibExtTest.MachineLearning.Attention.PositiveRandomFeatures
