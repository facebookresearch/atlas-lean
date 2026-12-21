/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DiophantineApproximation.SquarePyramidalMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Filter Topology MetaMathlibExt

-- The first moment includes the lower endpoint and nonintegral cutoffs.
example : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
    |∑ n ∈ Finset.Icc 1 ⌊t⌋₊, |Real.sqrt (squarePyramidalNumber n) -
      round (Real.sqrt (squarePyramidalNumber n))| - t / 4| ≤ C * t ^ (3 / 4 : ℝ) := by
  have h := sum_dist_round_sqrt_squarePyramidal_pow 1 le_rfl
  norm_num at h
  exact h

-- Dividing the second moment by the real cutoff gives the limiting mean square.
example : Tendsto (fun t : ℝ => (∑ n ∈ Finset.Icc 1 ⌊t⌋₊,
    |Real.sqrt (squarePyramidalNumber n) - round (Real.sqrt (squarePyramidalNumber n))| ^ 2) / t)
    atTop (𝓝 (1 / 12)) := by
  obtain ⟨C, hC⟩ := sum_dist_round_sqrt_squarePyramidal_pow 2 (by decide)
  apply tendsto_sub_nhds_zero_iff.mp
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun t : ℝ => C / t ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop 1] with t h
  have ht0 : 0 < t := by linarith
  have hb := hC t h
  norm_num at hb
  rw [Real.norm_eq_abs, show (1 : ℝ) / 12 = t / 12 / t by field_simp,
    ← sub_div, abs_div, abs_of_pos ht0]
  simp only [sq_abs]
  refine (div_le_div_of_nonneg_right hb ht0.le).trans_eq ?_
  have he : t ^ (3 / 4 : ℝ) * t ^ (1 / 4 : ℝ) = t := by
    rw [← Real.rpow_add ht0]
    norm_num
  rw [div_eq_div_iff ht0.ne' (by positivity), mul_assoc, he]
