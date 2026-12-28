/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ReciprocalCopyCensorCalibration
import Mathlib.Tactic

/-! # Direction reversal in a censored address-pair survey

Vadhan uses collision probabilities of independent samples. Controlled copying and separate
private retention of the two addresses are introduced here.

Source: [Salil P. Vadhan, *Pseudorandomness* (§6.2, independent agreement, p.
180)][vadhan2012pseudorandomness]. -/

namespace ReciprocalCopyCensorCalibrationTest
open MathlibExt.Probability.ReciprocalCopyCensorCalibration

example : panel (fun _ : Bool ↦ 1/2) (fun _ ↦ 1/2) (fun _ ↦ 1) (fun _ ↦ 1) 1 true true
    = (3/4:ℝ) := by norm_num [panel]

end ReciprocalCopyCensorCalibrationTest
