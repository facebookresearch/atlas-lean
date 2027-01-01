/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bayesian.PosteriorSignRisk
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # Sign decisions for point masses -/

open MeasureTheory Cslib.MachineLearning.Bayesian

example : localFalseSignRate (Measure.dirac 0) = 1 := by
  simp [localFalseSignRate, Measure.real]

example : localFalseSignRate (Measure.dirac 1) = 0 := by
  simp [localFalseSignRate, Measure.real]

example : localFalseSignRate (Measure.dirac (-1)) = 0 := by
  simp [localFalseSignRate, Measure.real]

example : 1 ≤ localFalseSignRate (Measure.dirac 0) := by
  simpa [Measure.real] using mass_zero_le_localFalseSignRate (Measure.dirac 0)
