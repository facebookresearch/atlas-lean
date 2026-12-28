/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.IsolatedBucketUptakeRoot
import Mathlib.Tactic

/-! # Unknown activation in an isolation census

Vadhan counts unique neighbours of a selected set. The independently activated inventory model and
calibration question are introduced here.

Source: [Salil P. Vadhan, *Pseudorandomness* (§4.5, Problem 4.10(1), p.
126)][vadhan2012pseudorandomness]. -/

namespace IsolatedBucketUptakeRootTest
open MathlibExt.Probability.IsolatedBucketUptakeRoot

open Polynomial

example : singles (X:ℝ[X]) (1/2) 2 = 0 ∧ singles (X:ℝ[X]) (1/2) 1 = 1/4 := by
  norm_num [singles]

end IsolatedBucketUptakeRootTest
