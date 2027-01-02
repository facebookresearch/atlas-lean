/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EwensPitman
import MathlibExt.Probability.EwensPitmanLargeDeviations
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Tests for the Ewens–Pitman rate and concentration prefactor -/

open ProbabilityTheory.EwensPitman MeasureTheory

example (α : ℝ) : blockCumulant α 0 = 0 := by simp [blockCumulant]

example (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : blockRate (1 / 2) x < ⊤ :=
  (blockRate_le_log (by norm_num) (by norm_num) hx).trans_lt ENNReal.ofReal_lt_top

example : blockPrefactor (1 / 2) 0 2 = 2 := by
  rw [blockPrefactor_zero _ (by decide)]
  norm_num

example : blockPrefactor (1 / 2) 1 1 = 9 := by
  norm_num [blockPrefactor, Real.Gamma_one, show Real.Gamma 2 = 1 by simp,
    show Real.Gamma 3 = 2 by simp [Nat.factorial]]

-- The nonnegative concentration restriction is necessary for this prefactor. At n = 1
-- the event is certain, but for α = 3/4 and θ = -3/8 the prefactor alone is below one.
example :
    blockPrefactor (3 / 4) (-3 / 8) 1 * Real.exp (-(1 : ℝ) * (blockRate (3 / 4) (1 / 2)).toReal) <
      (law (3 / 4) (-3 / 8) (by norm_num) (by norm_num) (by norm_num)).real
        {ω | (1 : ℝ) / 2 ≤ ((ω 1).parts.card : ℝ) / 1} := by
  have hg : 0 < Real.Gamma (5 / 8) := Real.Gamma_pos_of_pos (by norm_num)
  have hp : 4 / 3 < Real.sqrt Real.pi := by
    nlinarith [Real.sq_sqrt Real.pi_pos.le, Real.sqrt_nonneg Real.pi, Real.pi_gt_three]
  have hB : blockPrefactor (3 / 4) (-3 / 8) 1 = 4 / (3 * Real.sqrt Real.pi) := by
    unfold blockPrefactor
    norm_num [Real.Gamma_one, Real.Gamma_one_half_eq]
    field_simp
  rw [hB]
  have hE : Real.exp (-(1 : ℝ) * (blockRate (3 / 4) (1 / 2)).toReal) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ENNReal.toReal_nonneg)
  refine (mul_le_of_le_one_right (by positivity) hE).trans_lt ?_
  have hset : {ω : (m : ℕ) → m.Partition | (1 : ℝ) / 2 ≤ ((ω 1).parts.card : ℝ) / 1} =
      Set.univ := by
    ext ω
    norm_num
  rw [hset, probReal_univ, div_lt_iff₀ (by positivity)]
  linarith
