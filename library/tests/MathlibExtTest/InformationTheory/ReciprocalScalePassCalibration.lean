/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ReciprocalScalePassCalibration
import Mathlib.Tactic

/-! # Repeated reciprocal address jitter

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan uses polynomial evaluations as code symbols. The repeat-pass calibration with unknown reciprocal dilations and site offsets is proved here. -/

namespace ReciprocalScalePassCalibrationTest
open MathlibExt.InformationTheory.ReciprocalScalePassCalibration

example : (pass 2 1 2 (1/4) (fun _ ↦ 1)).eval 1 = 91/16 := by
  norm_num [pass,Finset.sum_range_succ,Polynomial.eval_add,Polynomial.eval_mul]

end ReciprocalScalePassCalibrationTest
