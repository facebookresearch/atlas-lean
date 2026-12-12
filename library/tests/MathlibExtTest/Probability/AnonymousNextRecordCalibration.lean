/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AnonymousNextRecordCalibration
import Mathlib.Tactic

/-! # Second records with the initial draw hidden

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent samples, p. 24; §6.1.2, finite source masses, pp. 171–173. Vadhan samples finite observations independently and describes source atoms. The anonymous record experiment and its backwards ambiguity test are proved here. -/

open MathlibExt.Probability.AnonymousNextRecordCalibration
namespace AnonymousNextRecordCalibrationTest
example : record 1 (fun _ ↦ 1/2) 1=1/2 := by
  have e : ((Finset.range 2).filter (0 < ·)).card=1 := by decide
  norm_num [record,Finset.sum_range_succ,e]
end AnonymousNextRecordCalibrationTest
