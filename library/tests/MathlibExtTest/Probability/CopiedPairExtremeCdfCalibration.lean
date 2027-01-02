/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CopiedPairExtremeCdfCalibration
import Mathlib.Tactic

/-! # Extreme distributions identify the source and, at an interior cut, the copy rate

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, finite independent oracle samples, p. 24; §3.5.4, sample dependence, pp. 68–69. Vadhan discusses independent oracle draws and randomness reuse in sampling. The copy-or-redraw protocol and its inverse are proved here. -/

open MathlibExt.Probability.CopiedPairExtremeCdfCalibration
namespace CopiedPairExtremeCdfCalibrationTest
-- Half copying and half redrawing a fair source places both below the cut with mass 3/8.
example : upper (1/2) (1/2)=3/8 := by norm_num [upper]
end CopiedPairExtremeCdfCalibrationTest
