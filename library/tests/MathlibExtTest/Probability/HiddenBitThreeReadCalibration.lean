/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HiddenBitThreeReadCalibration
import Mathlib.Tactic

/-! # Three-read calibration of a hidden binary walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transition matrices and powers, pp. 35–37. Vadhan describes transition matrices of finite walks. The binary hidden-observation model and its moment inversion are proved in the imported module. -/

open MathlibExt.Probability.HiddenBitThreeReadCalibration
namespace HiddenBitThreeReadCalibrationTest
-- A fair hidden bit with persistence one half and readings of mean 0 and 1 meets the hypotheses.
example := calibrate (1/2) (1/2) 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
-- That bit stays true with probability three quarters: the true-to-true entry of the transition
-- table `step` in `calibrate`.
example :
    let p : ℝ := 1/2; let r : ℝ := 1/2
    let step := fun i j : Bool ↦ (1-r)*(if j then p else 1-p)+r*(if i=j then 1 else 0)
    step true true=3/4 := by norm_num
end HiddenBitThreeReadCalibrationTest
