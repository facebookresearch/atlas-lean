/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PooledLastClockOrderReflection
import Mathlib.Tactic

/-! # Order reflection from a partially timed last-finisher menu lottery

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, Theorem 2.21, p. 22. Vadhan treats independent random observations. The censored late-last readout and order reflection across untimed and timed clock menus are local. -/

namespace PooledLastClockOrderReflectionTest
open Real Finset MathlibExt.Probability.PooledLastClockOrderReflection

-- For `d > 0`, a timed singleton anchors the absolute scale without a competing finisher.
example (a d : ℝ) : report {false} (fun _ ↦ a) d false = exp (-(a*d)) := by
  simp [report]

end PooledLastClockOrderReflectionTest
