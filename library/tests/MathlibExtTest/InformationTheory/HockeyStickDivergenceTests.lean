/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.NormNum
import MathlibExt.InformationTheory.HockeyStickDivergence

open MathlibExt.InformationTheory.HockeyStickDivergence
open MathlibExt.Probability.TotalVariationDistance
open scoped ENNReal NNReal

private noncomputable def quarter : PMF Bool :=
  PMF.ofFintype (fun b ↦ ENNReal.ofReal (if b then 1 / 4 else 3 / 4)) (by
    rw [Fintype.sum_bool]
    change ENNReal.ofReal (1 / 4) + ENNReal.ofReal (3 / 4) = 1
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

private theorem quarter_true : (quarter true).toReal = 1 / 4 := by
  simp [quarter]

private theorem quarter_false : (quarter false).toReal = 3 / 4 := by
  simp [quarter, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (3 / 4 : ℝ))]

-- With c = 0 the two masses of p contribute 1/4 and 3/4, even when p = q.
example : hockeyStick quarter quarter 0 = 1 := by
  rw [hockeyStick_eq_tsum, tsum_fintype, Fintype.sum_bool]
  norm_num [quarter_true, quarter_false, ENNReal.toReal_div, max_def]

-- A factor below one gives a positive answer even for identical distributions.
example : hockeyStick quarter quarter (1 / 2) = 1 / 2 := by
  rw [hockeyStick_eq_tsum, tsum_fintype, Fintype.sum_bool]
  norm_num [quarter_true, quarter_false, ENNReal.toReal_div, NNReal.coe_div, max_def]

-- On {true}, the excess is 1 - 2 * (1/4); the false term contributes zero.
example : hockeyStick (PMF.pure true) quarter 2 = 1 / 2 := by
  rw [hockeyStick_eq_tsum, tsum_fintype, Fintype.sum_bool]
  norm_num [quarter_true, quarter_false, PMF.pure_apply, ENNReal.toReal_div, max_def]

-- Reversing the distributions leaves the mass 3/4 on the atom where q is zero.
example : hockeyStick quarter (PMF.pure true) 2 = 3 / 4 := by
  rw [hockeyStick_eq_tsum, tsum_fintype, Fintype.sum_bool]
  norm_num [quarter_true, quarter_false, PMF.pure_apply, ENNReal.toReal_div, max_def]

-- At the threshold c = 4 the true term is exactly zero, not positive.
example : hockeyStick (PMF.pure true) quarter 4 = 0 := by
  rw [hockeyStick_eq_tsum, tsum_fintype, Fintype.sum_bool]
  norm_num [quarter_true, quarter_false, PMF.pure_apply, ENNReal.toReal_div, max_def]

-- This checks the countable interface without relying on `tsum_fintype`.
example (c : ℝ≥0) : hockeyStick (PMF.pure (0 : ℕ)) (PMF.pure 1) c = 1 := by
  rw [hockeyStick_eq_tsum, tsum_eq_single (0 : ℕ)]
  · simp [PMF.pure_apply]
  · intro n hn
    simp [PMF.pure_apply, hn, mul_nonneg c.coe_nonneg ENNReal.toReal_nonneg]

-- Against q(n) = 2^(-n-1), only n = 0 can contribute: its excess is 1 - 1/2.
private noncomputable def geometricHalf : PMF ℕ := by
  refine ⟨fun n ↦ (2 : ℝ≥0∞)⁻¹ ^ (n + 1), ?_⟩
  have h : HasSum (fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (n + 1))
      (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) := CompleteLattice.summable.hasSum
  rwa [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel (by norm_num) (by simp)] at h

example : hockeyStick (PMF.pure (0 : ℕ)) geometricHalf 1 = 1 / 2 := by
  have h₀ : geometricHalf 0 = (2 : ℝ≥0∞)⁻¹ := by
    change (2 : ℝ≥0∞)⁻¹ ^ (0 + 1 : ℕ) = _
    simp
  rw [hockeyStick_eq_tsum, tsum_eq_single (0 : ℕ)]
  · norm_num [PMF.pure_apply, h₀, ENNReal.toReal_inv, max_def]
  · intro n hn
    simp [PMF.pure_apply, hn, ENNReal.toReal_nonneg]

-- The total variation value is computed independently for two distinct Dirac measures.
example : totalVariationDist (PMF.pure (0 : ℕ)).toMeasure (PMF.pure 1).toMeasure = 1 := by
  simp [PMF.toMeasure_pure, totalVariationDist_dirac]

-- Client check: apply the factor-one bridge on a countably infinite alphabet.
example : hockeyStick (PMF.pure (0 : ℕ)) (PMF.pure 1) 1 = 1 := by
  rw [hockeyStick_one]
  simp [PMF.toMeasure_pure, totalVariationDist_dirac]
