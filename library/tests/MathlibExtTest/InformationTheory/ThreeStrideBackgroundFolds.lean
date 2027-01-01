/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ThreeStrideBackgroundFolds
import Mathlib.Tactic

/-! # Three stride readings with an unknown background

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2.4, Construction 5.23, p. 148. Vadhan groups symbols at geometric evaluation sites. The three-stride experiment with a hidden multiplier and background is proved here. -/

namespace ThreeStrideBackgroundFoldsTest
open MathlibExt.InformationTheory.ThreeStrideBackgroundFolds
example : sample (Polynomial.X^2 : Polynomial ℚ) 1 2 2 3 = 145 := by norm_num [sample]
end ThreeStrideBackgroundFoldsTest
