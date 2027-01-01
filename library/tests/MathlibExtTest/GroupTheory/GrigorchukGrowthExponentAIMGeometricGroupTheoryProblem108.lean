/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GrigorchukGrowthExponentAIMGeometricGroupTheoryProblem108
import Mathlib.Tactic.Linarith

namespace MathlibExtTest.GroupTheory.GrigorchukGrowthExponentAIMGeometricGroupTheoryProblem108

open MathlibExt.GroupTheory.GrigorchukGrowthExponentAIMGeometricGroupTheoryProblem108Wanted
open Filter Topology

example : ∃ α ∈ Set.Ioo (3 / 4 : ℝ) 1,
    Tendsto (fun n : ℕ => Real.log (Real.log ((grigBall n).ncard)) / Real.log n) atTop (𝓝 α) := by
  let f (r : ℝ) := r ^ 3 - r ^ 2 - 2 * r - 4
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hz : 0 ∈ Set.Icc (f (12 / 5)) (f (5 / 2)) := by constructor <;> norm_num [f]
  obtain ⟨r, ⟨hl, hu⟩, hc⟩ := intermediate_value_Icc (by norm_num : (12 / 5 : ℝ) ≤ 5 / 2)
    hf.continuousOn hz
  have hr : 0 < r := by linarith
  have hlog := Real.log_pos (by linarith : 1 < r)
  refine ⟨_, ⟨(lt_div_iff₀ hlog).mpr ?_, (div_lt_one hlog).mpr ?_⟩,
    grigorchukGrowthExponent_holds r hr hc⟩
  · have h : r ^ 3 < (2 : ℝ) ^ 4 :=
      (pow_le_pow_left₀ hr.le hu 3).trans_lt (by norm_num)
    have hh := Real.log_lt_log (pow_pos hr 3) h
    rw [Real.log_pow, Real.log_pow] at hh
    push_cast at hh
    linarith
  · exact Real.log_lt_log (by norm_num) (by linarith)

end MathlibExtTest.GroupTheory.GrigorchukGrowthExponentAIMGeometricGroupTheoryProblem108
