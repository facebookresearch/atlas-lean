/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FunctionalAnalysis.VolterraPositiveSeries
import Mathlib.Analysis.SpecificLimits.Normed

open MathlibExt.Analysis.FunctionalAnalysis.VolterraOperator Set
open scoped Ring

local notation "V" => volterraOperator

-- Jiří Lebl, *Basic Analysis I*, v6.3, §6.3, Example 6.3.3, p. 250. Starting at one, three
-- Picard updates for y′ = y give the cubic Taylor polynomial, here on the positive unit interval.
example (x : Icc (0 : ℝ) 1) : (1 + V (1 + V (1 + V 1)) : VolterraSpace) x =
    1 + (x : ℝ) + (x : ℝ)^2 / 2 + (x : ℝ)^3 / 6 := by
  have h₁ := volterra_pow_one_apply 1 x
  have h₂ := volterra_pow_one_apply 2 x
  have h₃ := volterra_pow_one_apply 3 x
  change (V 1) x = _ at h₁
  change (V (V 1)) x = _ at h₂
  change (V (V (V 1))) x = _ at h₃
  simp only [map_add, add_apply]
  change 1 + ((V 1) x + ((V (V 1)) x + (V (V (V 1))) x)) = _
  rw [h₁, h₂, h₃]; norm_num [Nat.factorial]; ring

-- The fourth power attains 1/24, not merely an upper estimate.
example : ‖V ^ 4‖ = (1 : ℝ) / 24 := by rw [norm_volterra_pow_eq]; norm_num [Nat.factorial]

-- The sufficiency direction is not restricted to nonnegative coefficients.
example : Summable (fun n : ℕ ↦ (-2 : ℝ) ^ n • V ^ n) :=
  (summable_volterra_series_iff _).mpr (Real.summable_pow_div_factorial (-2))

-- Coefficients n! cancel the factorial weight; the resulting operators are not summable.
example : ¬Summable (fun n : ℕ ↦ (n.factorial : ℝ) • V ^ n) := by
  intro h
  have bad := (summable_volterra_series_iff _).mp h
  have hc : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by simpa [Nat.factorial_ne_zero] using bad
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hc.tendsto_atTop_zero)

-- A genuinely infinite positive series with exact norm two.
example : ‖∑' n : ℕ, ((n.factorial : ℝ) * (1/2 : ℝ)^n) • V ^ n‖ = 2 := by
  have e (n : ℕ) : (n.factorial : ℝ) * (1/2 : ℝ)^n / n.factorial = (1/2 : ℝ)^n := by
    field_simp
  rw [norm_tsum_volterra_of_nonneg _ (fun n ↦ by positivity)
    (summable_geometric_two.congr (fun n ↦ (e n).symm))]
  simpa only [e] using tsum_geometric_two

-- Gain two lies outside the strict-contraction regime, but the inverse still has an exact norm.
example : IsUnit (1 - (2 : ℝ) • V) ∧ ‖(1 - (2 : ℝ) • V)⁻¹ʳ‖ = Real.exp 2 :=
  isUnit_one_sub_volterra_and_norm_inverse (by norm_num)
