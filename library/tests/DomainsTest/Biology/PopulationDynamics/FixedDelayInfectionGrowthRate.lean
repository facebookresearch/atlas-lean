/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.FixedDelayInfectionGrowthRate
import Mathlib.Tactic.NormNum

/-!
# Tests for the growth rate of the fixed-delay infection model

* Without delay the root of `R₀ = 1 + r / d_y` is `d_y (R₀ - 1)`: for `d_y = 2`, `R₀ = 3` it is `4`.
* For `d_y = 1`, `τ = 1` and `R₀ = 2` the root is positive and above `-1`.
* For `R₀ = 1` the root is `0`.
* The characteristic function is nonpositive at `r = -d_y`.
* For `d_y = 1`, no delay and `R₀ = 1`, the constant function `1 = e^{0 t}` solves the linearized
  equation.
-/

namespace DomainsTest.Biology.PopulationDynamics.FixedDelayInfectionGrowthRate

open Domains.Biology.PopulationDynamics.FixedDelayInfectionGrowthRate

/-- Without delay, `d_y = 2` and `R₀ = 3`, the root is `4`. -/
example : characteristic 2 0 4 = 3 := by
  norm_num [characteristic]

/-- For `d_y = 1`, `τ = 1` and `R₀ = 2` every root is above `-1` and positive. -/
example (r : ℝ) (h : 2 = characteristic 1 1 r) : -1 < r ∧ 0 < r := by
  obtain ⟨-, hroot⟩ := existsUnique_characteristic_eq (dy := 1) (τ := 1) one_pos zero_le_one
    (R₀ := 2) two_pos
  obtain ⟨h1, h2⟩ := hroot r h
  refine ⟨h1, ?_⟩
  have h3 : SignType.sign (2 - 1 : ℝ) = 1 := sign_pos (by norm_num)
  rw [h3] at h2
  exact sign_eq_one_iff.1 h2

/-- For `R₀ = 1` the unique root is `0`. -/
example (r : ℝ) (h : 1 = characteristic 3 2 r) : r = 0 := by
  obtain ⟨⟨r₀, -, huniq⟩, -⟩ := existsUnique_characteristic_eq (dy := 3) (τ := 2)
    (by norm_num) (by norm_num) (R₀ := 1) one_pos
  rw [huniq r h, huniq 0 (characteristic_zero 3 2).symm]

/-- At `r = -d_y` the characteristic function is nonpositive. -/
example : characteristic 5 1 (-5) ≤ 0 :=
  characteristic_nonpos (by norm_num) 1 le_rfl

/-- For `λ = β = d_x = d_y = 1`, `d_w = 0` and no delay, `R₀ = 1`, so `e^{0 t}` is a solution. -/
example : MathlibExt.Analysis.ODE.DelayInstability.IsSolution 0
    (MathlibExt.Analysis.ODE.DelayInstability.pointDelay le_rfl
      ((-(1 : ℝ)) • ContinuousLinearMap.id ℝ ℝ)
      ((1 * (1 / 1) * Real.exp (-(0 * 0))) • ContinuousLinearMap.id ℝ ℝ))
    (MathlibExt.Analysis.ODE.DelayInstability.realExpSolution 0 1) :=
  (isSolution_exp_iff_characteristic_eq (dy := 1) (τ := 0) 1 1 1 0 0 one_pos le_rfl).2
    (by norm_num [characteristic])

end DomainsTest.Biology.PopulationDynamics.FixedDelayInfectionGrowthRate
