/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.ImproperIteratedIntegral

open ImproperIteratedIntegral Set Filter
open scoped Topology Real

local notation "K" => (fun x y : ℝ => (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2)

-- These cutoffs are positive, including the degenerate outer interval at n = 0.
private lemma reciprocal_cutoffs : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  exact .of_forall (fun n => (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))

-- Check the signs separately on this concrete sequence of cutoffs.
example : Tendsto (fun n : ℕ => ∫ y in (1 / ((n : ℝ) + 1))..1, ∫ x in (0 : ℝ)..1, K x y)
    atTop (𝓝 (-(π / 4))) := improper_iterated_integral_limits.1.comp reciprocal_cutoffs

example : Tendsto (fun n : ℕ => ∫ x in (1 / ((n : ℝ) + 1))..1, ∫ y in (0 : ℝ)..1, K x y)
    atTop (𝓝 (π / 4)) := improper_iterated_integral_limits.2.comp reciprocal_cutoffs

-- Subtracting the truncated integrals in this order gives a strictly positive limiting gap.
example : Tendsto (fun a : ℝ => (∫ x in a..1, ∫ y in (0 : ℝ)..1, K x y) -
    (∫ y in a..1, ∫ x in (0 : ℝ)..1, K x y)) (𝓝[>] 0) (𝓝 (π / 2)) := by
  obtain ⟨hx, hy⟩ := improper_iterated_integral_limits
  rw [show π / 2 = π / 4 - -(π / 4) by ring]
  exact hy.sub hx
