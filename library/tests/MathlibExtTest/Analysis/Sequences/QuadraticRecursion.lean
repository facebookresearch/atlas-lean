/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Sequences.QuadraticRecursion

/-! # Seeds inside, on, and outside the quadratic convergence interval -/

open Filter Set Topology

namespace QuadraticRecursionTest

private noncomputable def orbit (a : ℝ) : ℕ → ℝ
  | 0 => a
  | n + 1 => orbit a n ^ 2 + orbit a n

private lemma step (a : ℝ) (n : ℕ) : orbit a (n + 1) = orbit a n ^ 2 + orbit a n := rfl

example (n : ℕ) : 1 + (n : ℝ) ≤ orbit 1 n := by
  simpa [orbit] using Real.quadratic_recursion_linear_lower_bound (step 1)
    (by norm_num [orbit]) n

-- A negative seed outside the interval enters the positive half-line after one step.
example : orbit (-2) 1 = 2 ∧ Tendsto (orbit (-2)) atTop atTop := by
  refine ⟨by norm_num [orbit], Real.quadratic_recursion_tendsto_atTop (step _) ?_⟩
  norm_num [orbit, mem_Icc]

example : Tendsto (orbit (-1)) atTop (𝓝 0) ∧ Tendsto (orbit 0) atTop (𝓝 0) := by
  constructor <;> apply (Real.quadratic_recursion_tendsto_iff (step _)).mpr <;>
    norm_num [orbit, mem_Icc]

example : Tendsto (orbit (-1/2)) atTop (𝓝 0) := by
  apply (Real.quadratic_recursion_tendsto_iff (step _)).mpr
  norm_num [orbit, mem_Icc]

-- In the opposite direction, an asserted finite limit for the seed 1 contradicts the seed test.
example (b : ℝ) : ¬ Tendsto (orbit 1) atTop (𝓝 b) := by
  intro hb
  have h := ((Real.quadratic_recursion_tendsto_iff (step 1)).mp hb).1
  norm_num [orbit, mem_Icc] at h

end QuadraticRecursionTest
