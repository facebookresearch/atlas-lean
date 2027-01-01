/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairedMidpointRedirectCalibration
import Mathlib.Tactic

/-! # Two-anchor redirection of a hidden midpoint

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transitions, pp. 35–37. Vadhan composes finite walk distributions. The two-anchor intervention is defined here. Reconstruction and uniqueness for data generated
by the model are proved here. -/

namespace PairedMidpointRedirectCalibrationTest
open MathlibExt.Probability.PairedMidpointRedirectCalibration
example : redirect (fun _ : Bool ↦ (1/2:ℝ))
    (fun i (_ : Unit) ↦ if i then 1 else 0) true false () = 1 := by
  norm_num [redirect,Fintype.sum_bool]
end PairedMidpointRedirectCalibrationTest
