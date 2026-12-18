/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.MetronomicChemotherapy
import Mathlib.Tactic.NormNum

/-! Tests for the metronomic chemotherapy model: the tumour volume at the start and under a
complete Norton–Simon kill, one bolus dose, the argument of the logarithm for one dose, the
fast-clearance objective, and the hypotheses of `equal_dose_optimality` on concrete values. -/

open Real

open Domains.Biology.Biophysics.MetronomicChemotherapy

/-- The volume starts at `L₀`. -/
example : tumourVolume 1 2 1 (fun _ => 0) 0 = 1 := tumourVolume_zero two_pos one_pos

/-- Under the effect `ρ = 1` the Norton–Simon factor `1 - ρ` vanishes and the volume stays at
`L₀`. -/
example (t : ℝ) : tumourVolume 3 2 1 (fun _ => 1) t = 1 := by
  simp only [tumourVolume, sub_self, intervalIntegral.integral_zero, mul_zero, neg_zero, exp_zero,
    mul_one]
  rw [exp_log (by norm_num)]
  norm_num

/-- Without an effect the volume follows the Gompertz curve
`θ exp (log (L₀ / θ) e^{-ξ t})`. -/
example (t : ℝ) : tumourVolume 3 2 1 (fun _ => 0) t = 2 * exp (log (1 / 2) * exp (-(3 * t))) := by
  simp [tumourVolume]

/-- One bolus of `3` at time `0` with `λ = 1` and `σ = 2`: the concentration at time `1` is
`6 e^{-1}`. -/
example : bolusConcentration 1 2 ![0] ![3] 1 = 6 * exp (-1) := by
  rw [bolusConcentration_eq]
  norm_num
  ring

/-- Before the first dose the concentration is `0`. -/
example : bolusConcentration 1 2 ![1] ![3] (1 / 2) = 0 := by
  rw [bolusConcentration_eq]
  norm_num

/-- For one dose `d` at `t₁`, the argument of the logarithm is
`(d + k) / (d e^{λ (t₁ - T)} + k)`. -/
example (lam k T t₁ d : ℝ) :
    effectLogArgument lam k T ![t₁] ![d] = (d + k) / (d * exp (lam * (t₁ - T)) + k) := by
  simp [effectLogArgument, Fin.snoc]

/-- Two doses `1` with `k̃₂ = 1`: `f̂₁ = (1 + 1)^2 = 4`. -/
example : fastClearanceObjective 1 ![(1 : ℝ), 1] = 4 := by
  norm_num [fastClearanceObjective, Fin.prod_univ_two]

/-- The hypotheses of `equal_dose_optimality` hold for concrete values, so its clauses apply. -/
example : (∀ TR : ℝ, log (1 + 1 / (1 / 1)) < TR ↔ 2 ≤ ⌈TR / log (1 + 1 / (1 / 1))⌉) :=
  (equal_dose_optimality (ξ := 1) (θ := 2) (L₀ := 1) (T := 1) (lam := 1) (σ := 1) (k₁ := 1)
    (k₂ := 1) (kt := 1 / 1) (dmin := 1) (dmax := 2) one_pos two_pos one_pos one_lt_two one_pos
    one_pos one_pos one_pos one_pos rfl one_pos one_lt_two).2.2.2.2.2.2.2.2.1
