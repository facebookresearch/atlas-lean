/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ThreeBoostReaderCalibration
import Mathlib.Tactic

open InformationTheory

-- For original odds one and bounds one and four the best middle boost is 13/7,
-- and this yields success probability 13/20, halfway between 1/2 and 4/5.
example : let P := fun x : ℝ => x/(1+x)
    P (13/7)=(P 1+P 4)/2 := by
  intro P
  have h := (three_boost_reader_calibration 1 2 4 1 1 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.1
  convert h using 1 <;> norm_num [P]
