/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.GaltonWatson
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The Laplace transform and tilted second moment of one founder

For an offspring probability law, a positive size scale `d`, and a nonnegative tilt `t`,
the Laplace transform of the scaled generation size is strictly positive at every age.
For `t > 0`, its squared-size integrand `y² exp (-t y)` is bounded by `2 / t²` for all `y ≥ 0`.
-/

@[expose] public section

namespace WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted

open MeasureTheory ProbabilityTheory Real MathlibExt.Probability.GaltonWatson

/-- Laplace transform of the size at age `j` of one founder, divided by scale `d`. -/
noncomputable def founderFactor (p : Measure ℕ) (d t : ℝ) (j : ℕ) :=
  ∫ y : ℕ, exp (-(t * ((y : ℝ) / d))) ∂law p j

/-- Tilted second moment of the rescaled single-founder size at age `j`. -/
noncomputable def founderSquare (p : Measure ℕ) (d t : ℝ) (j : ℕ) :=
  ∫ y : ℕ, exp (-(t * ((y : ℝ) / d))) * ((y : ℝ) / d) ^ 2 ∂law p j

/-- The mean of a count weighted by the corresponding power of `z`. -/
noncomputable def markedCount (b : Measure ℕ) (z : ℝ) := ∫ i : ℕ, z ^ i * i ∂b

/-- Uniform bound on the exponentially tilted square. -/
theorem exp_sq_bound {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) :
    exp (-(t * y)) * y ^ 2 ≤ 2 / t ^ 2 := by
  rw [exp_neg, mul_comm, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (sq_pos_of_pos ht)]
  have h := Real.pow_div_factorial_le_exp (t * y) (mul_nonneg ht.le hy) 2
  norm_num [mul_pow] at h
  linarith only [h, mul_comm (t ^ 2) (y ^ 2)]

/-- The normalizer of every finite single-founder tilt is strictly positive. -/
theorem founderFactor_pos (p : Measure ℕ) [IsProbabilityMeasure p] {d t : ℝ}
    (hd : 0 < d) (ht : 0 ≤ t)
    (j : ℕ) : 0 < founderFactor p d t j := by
  apply integral_exp_pos
  refine Integrable.of_bound measurable_from_nat.aestronglyMeasurable 1 (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (div_nonneg (Nat.cast_nonneg y) hd.le)))

end WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted
