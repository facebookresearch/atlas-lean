/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CubicHermiteGapTwin
import Mathlib.Tactic

/-! # Two-site cubic Hermite measurements at a hidden gap

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan uses point evaluations for polynomial messages. The hidden-gap slope-and-value scheme and its positive twin criterion are derived here. -/

namespace CubicHermiteGapTwinTest
open MathlibExt.InformationTheory.CubicHermiteGapTwin

example : word 0 2 1 1=word (-9/4) 2 1 2 := by norm_num [word]

end CubicHermiteGapTwinTest
