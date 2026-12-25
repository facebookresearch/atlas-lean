/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.Uniform.ExponentialEstimate

open ArithmeticFunction vonMangoldt Filter PerronKernel Real

#print axioms ArithmeticFunction.vonMangoldt.exists_firstMean_error

example : ∃ b K : ℝ, 0 < b ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
    |firstMean (residueClass (1 : ZMod 1)) x - x / 2| ≤ K * x * exp (-b * √(Real.log x)) := by
  obtain ⟨b, K, hb, _, hk, h⟩ := exists_firstMean_error (B := 1) one_pos
  refine ⟨b, K, hb, hk, ?_⟩
  filter_upwards [h, tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x hx hl
  simpa using hx (q := 1) (by simpa using hl) 1 isUnit_one
