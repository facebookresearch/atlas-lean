/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.IslandsEconomyVolatility
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # GDP volatility in two small islands economies -/

namespace DomainsTest.Economics.IslandsEconomyVolatility

open MeasureTheory ProbabilityTheory Filter Domains.Economics.IslandsEconomyVolatility
open scoped Topology

-- Two firms of sizes `1` and `3` with common volatility `2`: the Herfindahl root is `√10 / 4`,
-- so GDP growth has standard deviation `√10 / 2`, whatever the shocks are.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ε S' : Fin 2 → Ω → ℝ) (hε : ∀ i, MemLp (ε i) 2 P) (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hvar : ∀ i, Var[ε i; P] = 1) (hcov : ∀ i j, i ≠ j → cov[ε i, ε j; P] = 0)
    (hgrowth : ∀ i ω, (S' i ω - ![(1 : ℝ), 3] i) / ![(1 : ℝ), 3] i = 2 * ε i ω) :
    Real.sqrt Var[fun ω => (∑ i, S' i ω - ∑ i, ![(1 : ℝ), 3] i) / ∑ i, ![(1 : ℝ), 3] i; P] =
      Real.sqrt 10 / 2 := by
  rw [((gdp_volatility_islands_economy P).1 2 ![1, 3] (fun _ => 2) ε S'
    (by intro i; fin_cases i <;> norm_num) (fun _ => by norm_num) hε hmean hvar hcov
    hgrowth).2 2 (fun _ => rfl)]
  have hh : ∑ i : Fin 2, (![(1 : ℝ), 3] i / ∑ j : Fin 2, ![(1 : ℝ), 3] j) ^ 2 = 10 / 4 ^ 2 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rw [hh, Real.sqrt_div (by norm_num) (4 ^ 2), Real.sqrt_sq (by norm_num)]
  ring

-- Equal sizes `2` are independent and identically distributed: the Herfindahl root of `N` firms
-- is `1 / √N`, and `√N h_N` tends to `E[2²]^{1/2} / E[2] = 1`.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    ∀ᵐ _ω ∂P, Tendsto (fun N : ℕ => Real.sqrt N *
      Real.sqrt (∑ _i ∈ Finset.range N, ((2 : ℝ) / ∑ _j ∈ Finset.range N, (2 : ℝ)) ^ 2)) atTop
        (𝓝 1) := by
  have h := (gdp_volatility_islands_economy P).2 (fun _ _ => 2) (fun _ _ => two_pos)
    (memLp_const 2) (fun _ _ _ => indepFun_const_left 2 _)
    (fun _ => IdentDistrib.refl aemeasurable_const)
  have hc : Real.sqrt (∫ _ : Ω, (2 : ℝ) ^ 2 ∂P) / ∫ _ : Ω, (2 : ℝ) ∂P = 1 := by
    simp only [integral_const, probReal_univ, one_smul]
    rw [Real.sqrt_sq (by norm_num)]
    norm_num
  filter_upwards [h] with ω hω
  simpa only [hc] using hω.1

end DomainsTest.Economics.IslandsEconomyVolatility
