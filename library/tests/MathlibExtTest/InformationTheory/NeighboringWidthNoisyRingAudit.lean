/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.NeighboringWidthNoisyRingAudit
import Mathlib.Tactic

/-! # Noisy window tests of a circular error location

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, indexed word discrepancies, pp. 132–134. Vadhan compares transmitted and received words by coordinate. The two-width location audit and unknown detector calibration are proved here. -/

namespace NeighboringWidthNoisyRingAuditTest
open MathlibExt.InformationTheory.NeighboringWidthNoisyRingAudit
example : readout (fun _ : ZMod 3 ↦ 1/3) (1/4) (1/2) 2 0 = 7/12 := by
  norm_num [readout,Finset.sum_range_succ]
end NeighboringWidthNoisyRingAuditTest
