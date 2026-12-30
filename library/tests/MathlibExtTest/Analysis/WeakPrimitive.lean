/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.WeakPrimitive

open MeasureTheory Set MathlibExt.Analysis.WeakPrimitive
open WantedExt.Biology.Epidemiology.SISRecruitmentFreeBoundaryWanted (IsWeakDeriv1D)

example {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1)) (hw : IsWeakDeriv1D 1 u 0) :
    u 1 = u 0 := by
  have h := sub_eq_integral zero_lt_one hu integrableOn_zero hw
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [sub_eq_zero] using h
