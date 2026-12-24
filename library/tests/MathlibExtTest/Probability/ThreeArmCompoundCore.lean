/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ThreeArmCompoundCore
import Mathlib.Tactic

/-! # Maximal compound increments behind contaminated batch histograms

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, Theorem 2.21, p. 22. Vadhan discusses independently repeated experiments. The three-arm polynomial identification criterion is local. -/

namespace ThreeArmCompoundCoreTest
open Polynomial MathlibExt.Probability.ThreeArmCompoundCore

example : record (C (1/4)) (C (3/4)*X^2) (X^2) = C (1/4)+C (3/4)*X^4 := by
  simp [record]; ring

end ThreeArmCompoundCoreTest
