/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SincSampling
import MathlibExt.NumberTheory.OddZetaDirichletBetaEulerTendstoIntegralSincPow

/-! # Tests for sampling powers of the sinc function -/

open MetaMathlibExt Real Filter Topology

-- The first power gives the sawtooth series on its open interval.
example (t : ℝ) (ht : 0 < t) (ht' : t < 2 * π) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, sin ((n + 1 : ℝ) * t) / (n + 1 : ℝ))
      atTop (𝓝 ((π - t) / 2)) := by
  have h := tendsto_sum_sin_pow_div_pow 1 le_rfl t (fun _ => ⟨ht, ht'⟩) (by omega) _
    (tendsto_integral_sinc_pow 1 le_rfl)
  simp only [pow_one] at h
  convert h using 2
  norm_num
  ring

-- At the interior point π the series even converges absolutely.
example : Summable (fun n : ℕ => |sin ((n + 1 : ℝ) * π) / (n + 1 : ℝ)|) := by
  have h (n : ℕ) : sin ((n + 1 : ℝ) * π) = 0 := by
    simpa using sin_nat_mul_pi (n + 1)
  simp [h]

-- Zero spacing is included for the second power.
example : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
    sin ((n + 1 : ℝ) * 0) ^ 2 / (n + 1 : ℝ) ^ 2) atTop (𝓝 0) := by
  convert tendsto_sum_sin_pow_div_pow 2 (by decide) 0 (by omega)
    (fun _ => ⟨le_rfl, by positivity⟩) _ (tendsto_integral_sinc_pow 2 (by decide)) using 2
  norm_num

-- The upper endpoint need not give the zero series.
example : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
    sin ((n + 1 : ℝ) * (2 * π / 3)) ^ 3 / (n + 1 : ℝ) ^ 3) atTop (𝓝 (π ^ 3 / 54)) := by
  convert tendsto_sum_sin_pow_div_pow 3 (by decide) (2 * π / 3) (by omega)
    (fun _ => ⟨by positivity, by norm_num⟩) _ (tendsto_integral_sinc_pow 3 (by decide)) using 2
  norm_num [Finset.sum_range_succ, Nat.factorial, Nat.choose]
  ring
