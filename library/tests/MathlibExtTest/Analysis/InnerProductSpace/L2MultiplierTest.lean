/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.InnerProductSpace.L2MultiplierTest
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

-- There exists a square-summable real sequence indexed by $\mathbb N$ that is not absolutely
-- summable.
example : ∃ b : ℕ → ℝ, Summable (fun n ↦ b n ^ 2) ∧ ¬ Summable fun n ↦ (1 : ℝ) * |b n| := by
  by_contra h
  push Not at h
  have := L2MultiplierTest.summable_sq_of_forall_summable_mul_abs (a := fun _ ↦ (1 : ℝ)) h
  simp only [one_pow] at this
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this.tendsto_atTop_zero)

-- For some square-summable $b:\mathbb N\to\mathbb R$, the sequence
-- $(|b(n)|/\sqrt{n+1})_{n\in\mathbb N}$ is not summable.
example : ¬ ∀ b : ℕ → ℝ, Summable (fun n ↦ b n ^ 2) →
    Summable fun n : ℕ ↦ 1 / Real.sqrt ((n : ℝ) + 1) * |b n| := by
  intro h
  have hs := L2MultiplierTest.summable_sq_of_forall_summable_mul_abs
    (a := fun n : ℕ ↦ 1 / Real.sqrt ((n : ℝ) + 1)) h
  have hharm : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
    refine hs.congr fun n ↦ ?_
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa using hharm))

-- The test now applies to sequences of any sign: with the constant sequence `-1` it again
-- produces a square-summable sequence `b` with `(-|b n|)` not summable.
example : ∃ b : ℕ → ℝ, Summable (fun n ↦ b n ^ 2) ∧ ¬ Summable fun n ↦ (-1 : ℝ) * |b n| := by
  by_contra h
  push Not at h
  have := L2MultiplierTest.summable_sq_of_forall_summable_mul_abs (a := fun _ ↦ (-1 : ℝ)) h
  simp only [neg_one_sq] at this
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this.tendsto_atTop_zero)
