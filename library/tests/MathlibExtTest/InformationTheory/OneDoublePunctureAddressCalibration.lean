/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OneDoublePunctureAddressCalibration
import Mathlib.Tactic

/-! # Address recovery with a shared double-puncture survey

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan describes polynomial evaluation codes. The real-knot survey reads the factors gained when interpolation nodes are removed, with unknown site throughput. -/

namespace OneDoublePunctureAddressCalibrationTest
open MathlibExt.InformationTheory.OneDoublePunctureAddressCalibration

example : scans 2 0 1 1 1 1 1=scans 3 0 1 1 (2/3) (1/2) (1/3) := by norm_num [scans]

end OneDoublePunctureAddressCalibrationTest
