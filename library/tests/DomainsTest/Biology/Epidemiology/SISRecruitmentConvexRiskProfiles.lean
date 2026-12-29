/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SISRecruitmentConvexRiskProfiles
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the SIS recruitment profiles

Constant risk gives a full contact interval. Linear risks realise equality in
both endpoint thresholds, with opposite signs for the one-sided derivatives.
-/

namespace WantedExt.Biology.SISRecruitmentConvexRiskProfilesWanted

open MeasureTheory Set

example : HasContactIntervalProfile 1 2 1 0 1 (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (volume.restrict (Icc (0 : ℝ) 1)) := by
  refine ⟨fun _ _ => rfl, ?_, by simp, by simp, by simp, by simp⟩
  have e : deriv (deriv (fun _ : ℝ => (1 : ℝ))) = fun _ => 0 := by
    funext x
    simp
  simp only [HasInfectionDensity, e, mul_zero, add_zero, div_one, show (2 : ℝ) - 1 = 1 by norm_num]
  refine ⟨fun _ _ => zero_le_one, integrable_const _, fun B hB hs => ?_⟩
  have hB' := hs.trans Ioo_subset_Icc_self
  have hf : volume B ≠ ⊤ := ((measure_mono hB').trans_lt measure_Icc_lt_top).ne
  rw [Measure.restrict_apply hB, inter_eq_self_of_subset_left hB', setIntegral_const,
    smul_eq_mul, mul_one, measureReal_def, ENNReal.ofReal_toReal hf]

example : LeftBoundaryEquation 1 2 1 1 (fun x => 1 + Real.tanh 1 * (1 - x)) := by
  have hd := (((hasDerivAt_id' (1 : ℝ)).const_sub 1).const_mul (Real.tanh 1)).const_add 1
  have e := hd.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one))
  simp [LeftBoundaryEquation, e]
  ring

example : RightBoundaryEquation 1 2 1 0 (fun x => 1 + Real.tanh 1 * x) := by
  have hd := ((hasDerivAt_id' (0 : ℝ)).const_mul (Real.tanh 1)).const_add 1
  have e := hd.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one))
  simp [RightBoundaryEquation, e, Real.tanh_neg]
  ring

end WantedExt.Biology.SISRecruitmentConvexRiskProfilesWanted
