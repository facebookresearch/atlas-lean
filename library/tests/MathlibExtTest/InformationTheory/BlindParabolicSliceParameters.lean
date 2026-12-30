/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BlindParabolicSliceParameters
import Mathlib.Tactic

/-! # Hidden parameters for quadratic evaluation slices

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan encodes polynomials by evaluations. The common unknown sampling axis and its calibration are derived here. -/

namespace BlindParabolicSliceParametersTest
open MathlibExt.InformationTheory.BlindParabolicSliceParameters

example (x : ℝ) : ribbon 2 3 4 (2*x-1) = ribbon 3 (-10) 16 x := by dsimp [ribbon]; ring

end BlindParabolicSliceParametersTest
