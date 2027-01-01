/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HeavierRingBacktrackRival
import Mathlib.Tactic

/-! # The heavier rival for tagged ring backtracks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, p. 36. Vadhan describes walks by local transitions. The one-sided rival criterion and its edge-by-edge reconstruction are derived here. -/

namespace HeavierRingBacktrackRivalTest
open MathlibExt.Probability.HeavierRingBacktrackRival

example : transfer (fun _ ↦ 1/3) 3 2 = 3 := by norm_num [transfer]

end HeavierRingBacktrackRivalTest
