/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.Uniform.DiskLogDerivative

open Complex Metric

#print axioms Complex.DiskBound.neg_re_logDeriv_le_of_two_zeros
#print axioms Complex.DiskBound.norm_logDeriv_le

example (w : ℂ) : DiskBound (fun _ ↦ 1) w 0 where
  entire := differentiable_const _
  center := one_ne_zero
  bound := by simp

example {f : ℂ → ℂ} {w : ℂ} {M : ℝ} (h : DiskBound f w M)
    (hz : ∀ z ∈ closedBall w (1 / 6), f z ≠ 0) :
    ‖logDeriv f w‖ ≤ 144 * (M + 1) + 2 * M := by
  simpa using h.norm_logDeriv_le (mem_closedBall_self (by norm_num)) zero_lt_one
    (fun z hr he ↦ (hz z hr he).elim)
