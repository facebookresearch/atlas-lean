/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SharedLabelShutterRepeatStrata
import Mathlib.Tactic

/-! # Conditional histograms of labeled repeated observations

Vadhan studies coincidence between independent draws. The visibility gate and the three
independent cohort normalizations are additional features here.

Source: [Salil P. Vadhan, *Pseudorandomness* (§6.2, p. 180)][vadhan2012pseudorandomness]. -/

namespace SharedLabelShutterRepeatStrataTest
open MathlibExt.Probability.SharedLabelShutterRepeatStrata

example : mass (1/2) 2 1 1 = 1/8 ∧ mass (1/2) 2 0 1 = 1/16 := by norm_num [mass]

end SharedLabelShutterRepeatStrataTest
