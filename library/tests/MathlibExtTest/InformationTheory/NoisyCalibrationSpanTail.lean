/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.NoisyCalibrationSpanTail
import Mathlib.Tactic

open Real MeasureTheory InformationTheory

-- For a true span equal to the jitter width, doubling the cap from four
-- to eight increases the clipped mean by exactly one sixteenth.
example : let T := fun k : ℝ =>
      ∫ u in max (-1:ℝ) (-1-1/k)..max (-1) (min 1 (-1+1/k)),1-|u|
    (∫ t in (4:ℝ)..8,T t)=1/16 := by
  intro T
  have z := ((noisy_calibration_span_tail 1 (by norm_num)).2.1 rfl 4 (by norm_num)).2
  convert z using 1 <;> norm_num [T]
