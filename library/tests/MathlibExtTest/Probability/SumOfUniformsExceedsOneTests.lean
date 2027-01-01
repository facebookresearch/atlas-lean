/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SumOfUniformsExceedsOne
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-!
# Tests for the number of uniform draws until their sum exceeds one

* Exactly $2$ draws are needed with probability $1/2$, exactly $3$ with probability $1/3$ and
  exactly $4$ with probability $1/8$.
* The mean number of draws lies between $2.71$ and $2.72$.
* Two independent uniform draws sum to at most $1$ with probability $1/2$.

The examples have no hypothesis.
-/

namespace MathlibExtTest.Probability.SumOfUniformsExceedsOne

open MeasureTheory MathlibExt.Probability.SumOfUniformsExceedsOne
open scoped unitInterval

/-- Exactly $2$ draws are needed with probability $1/2$, exactly $3$ with probability $1/3$ and
exactly $4$ with probability $1/8$. -/
example : (Measure.infinitePi fun _ : ℕ => (volume : Measure I)).real
      {ω | drawsToExceedOne ω = 2} = 1 / 2 ∧
    (Measure.infinitePi fun _ : ℕ => (volume : Measure I)).real
      {ω | drawsToExceedOne ω = 3} = 1 / 3 ∧
    (Measure.infinitePi fun _ : ℕ => (volume : Measure I)).real
      {ω | drawsToExceedOne ω = 4} = 1 / 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [measureReal_drawsToExceedOne_eq (by norm_num)] <;>
    simp [Nat.factorial] <;> norm_num

/-- The mean number of draws lies between $2.71$ and $2.72$. -/
example : 2.71 < ∫ ω, (drawsToExceedOne ω : ℝ)
      ∂(Measure.infinitePi fun _ : ℕ => (volume : Measure I)) ∧
    ∫ ω, (drawsToExceedOne ω : ℝ) ∂(Measure.infinitePi fun _ : ℕ => (volume : Measure I)) <
      2.72 := by
  rw [integral_drawsToExceedOne]
  exact ⟨lt_trans (by norm_num) Real.exp_one_gt_d9, lt_trans Real.exp_one_lt_d9 (by norm_num)⟩

/-- Two independent uniform draws sum to at most $1$ with probability $1/2$. -/
example : (volume : Measure (Fin 2 → I)) {x | ∑ i, (x i : ℝ) ≤ 1} = 2⁻¹ := by
  rw [volume_sum_le_one]
  norm_num [Nat.factorial]

end MathlibExtTest.Probability.SumOfUniformsExceedsOne
