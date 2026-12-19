/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ExponentialScoreCalibration

open InformationTheory Real

-- A constant score and point-mass target do not require the target to have full support.
example := exponential_score_calibration (fun x : Bool => if x then (1:ℝ) else 0)
  (fun _ => (1:ℝ)/2) (fun _ => 1) (by intro x; cases x <;> norm_num) (by norm_num)
  (by norm_num) (by norm_num)
