/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Trigonometric.ComplexTangentPeriodicity

open scoped Real
open Complex

-- The value zero alone would not distinguish this regular point from a pole in Lean.
example : cos π ≠ 0 ∧ tan π = 0 := by
  simpa only [zero_add, tan_zero] using
    cos_add_pi_ne_zero_and_tan_add_pi (z := 0) (by rw [cos_zero]; exact one_ne_zero)
