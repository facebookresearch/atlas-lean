/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LurothPowerDimension
import Mathlib.Tactic.NormNum

/-! # Endpoint and critical measure tests for Lüroth power approximation -/

open MetaMathlibExt MeasureTheory Set
open scoped ENNReal

example : dimH (lurothWellApproximableSet (fun _ => 1)) = 1 := by
  simpa using (dimH_hausdorffMeasure_lurothWellApproximableSet_rpow 0 le_rfl).1

-- At exponent zero the critical measure is finite, not infinite.
example : μH[1] (lurothWellApproximableSet (fun _ => 1)) ≤ 1 := by
  rw [hausdorffMeasure_real]
  exact (measure_mono (lurothWellApproximableSet_subset_Ioc _)).trans_eq (by simp)

example : μH[2 / 3] (lurothWellApproximableSet (fun q => ((q : ℝ) ^ (1 / 2 : ℝ))⁻¹)) = ∞ := by
  have h := (dimH_hausdorffMeasure_lurothWellApproximableSet_rpow (1 / 2) (by norm_num)).2
    (by norm_num)
  norm_num at h ⊢
  exact h

example : dimH (lurothWellApproximableSet (fun q => (q : ℝ)⁻¹)) = ENNReal.ofReal (1 / 2) := by
  simpa [one_add_one_eq_two] using
    (dimH_hausdorffMeasure_lurothWellApproximableSet_rpow 1 zero_le_one).1
