/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.OddZetaDirichletBetaEulerTendstoIntegralSincPow

/-! # Tests for `MetaMathlibExt.tendsto_integral_sinc_pow`

The closed form is evaluated for `k = 1` (Dirichlet integral, `π/2`), `k = 2` (`π/2`),
`k = 3` (`3π/8`) and `k = 4` (`π/3`). Both parities of `k` are covered, as is the
even case where the middle term `(k - 2 ⌊k/2⌋)^(k-1)` is zero. -/

open Filter Topology

namespace MathlibExtTest.OddZetaDirichletBetaEulerTendstoIntegralSincPow

/-- `k = 1`: the Dirichlet integral `∫₀^∞ sin x / x dx = π / 2`. -/
example : Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, Real.sin x / x) atTop
    (𝓝 (Real.pi / 2)) := by
  have h := MetaMathlibExt.tendsto_integral_sinc_pow 1 le_rfl
  simp only [pow_one] at h
  convert h using 2
  norm_num
  ring

/-- `k = 2`: `∫₀^∞ (sin x / x)^2 dx = π / 2`. -/
example : Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (Real.sin x / x) ^ 2) atTop
    (𝓝 (Real.pi / 2)) := by
  convert MetaMathlibExt.tendsto_integral_sinc_pow 2 (by norm_num) using 2
  norm_num [Finset.sum_range_succ]
  ring

/-- `k = 3`: `∫₀^∞ (sin x / x)^3 dx = 3π / 8`. -/
example : Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (Real.sin x / x) ^ 3) atTop
    (𝓝 (3 * Real.pi / 8)) := by
  convert MetaMathlibExt.tendsto_integral_sinc_pow 3 (by norm_num) using 2
  norm_num [Finset.sum_range_succ, Nat.factorial, Nat.choose]
  ring

/-- `k = 4`: `∫₀^∞ (sin x / x)^4 dx = π / 3`. -/
example : Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (Real.sin x / x) ^ 4) atTop
    (𝓝 (Real.pi / 3)) := by
  convert MetaMathlibExt.tendsto_integral_sinc_pow 4 (by norm_num) using 2
  norm_num [Finset.sum_range_succ, Nat.factorial, Nat.choose]
  ring

end MathlibExtTest.OddZetaDirichletBetaEulerTendstoIntegralSincPow
