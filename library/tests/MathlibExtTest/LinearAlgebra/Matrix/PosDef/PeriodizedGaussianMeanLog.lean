/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PosDef.PeriodizedGaussianMeanLog

open Matrix MeasureTheory

variable {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}

-- The bound as stated.
example (hY : Y.PosDef) (hg : 0 < g) :
    ∫ x in Set.Icc (0 : Fin g → ℝ) 1, Real.log (hY.periodizedGaussian 2 x) ≤
      -Real.pi / (6 * (min √(hY.inv.succMin ⟨0, hg⟩) √(Real.pi / (3 * g))) ^ 2)
        - g * Real.log (min √(hY.inv.succMin ⟨0, hg⟩) √(Real.pi / (3 * g)))
        - g / 2 * Real.log (6 * g / (Real.pi * Real.exp 1)) :=
  hY.integral_log_periodizedGaussian_two_le hg

-- When `λ₁(Y⁻¹) ≥ √(π/(3g))`, so that `λ = √(π/(3g))`, the bound reads
-- `∫_F log f_Y(2; ·) ≤ -(g/2) log 2`.
example (hY : Y.PosDef) (hg : 0 < g)
    (hc : √(Real.pi / (3 * g)) ≤ √(hY.inv.succMin ⟨0, hg⟩)) :
    ∫ x in Set.Icc (0 : Fin g → ℝ) 1, Real.log (hY.periodizedGaussian 2 x) ≤
      -(g : ℝ) / 2 * Real.log 2 := by
  have h := hY.integral_log_periodizedGaussian_two_le hg
  have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  rw [min_eq_right hc, Real.sq_sqrt (by positivity), Real.log_sqrt (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_mul Real.pi_pos.ne' (Real.exp_pos 1).ne', Real.log_exp,
    show (6 : ℝ) * g = 2 * (3 * g) by ring, Real.log_mul two_ne_zero (by positivity)] at h
  have e : -Real.pi / (6 * (Real.pi / (3 * g))) = -(g : ℝ) / 2 := by
    field_simp
    ring
  rw [e] at h
  linear_combination h
