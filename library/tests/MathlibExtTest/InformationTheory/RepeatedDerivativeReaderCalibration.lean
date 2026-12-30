/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RepeatedDerivativeReaderCalibration
import Mathlib.Tactic

/-! # Repeated derivative-reader calibration

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan represents messages by polynomial evaluations. The differential reader and the identifiability result for two passes are proved here. -/

namespace RepeatedDerivativeReaderCalibrationTest
open MathlibExt.InformationTheory.RepeatedDerivativeReaderCalibration
example : pass (2:ℚ) 3 (Polynomial.X^2) = Polynomial.X^2 + 4*Polynomial.X + 6 := by
  simp [pass, Polynomial.derivative_pow, Polynomial.C_ofNat]; ring
end RepeatedDerivativeReaderCalibrationTest
