/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UntaggedFirstLastHitInverse
import Mathlib.Tactic

/-! # First and last success with hidden orientation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent repetitions, pp. 22–23; §2.3.1, sampling, p. 24. Vadhan describes independent repetitions. The pooled endpoint observation and the full censoring exception are proved here. -/

open MathlibExt.Probability.UntaggedFirstLastHitInverse
namespace UntaggedFirstLastHitInverseTest
example : readout (fun _ ↦ 1/2) 2 1=3/4 := by
  norm_num [readout,Finset.prod_range_succ]
end UntaggedFirstLastHitInverseTest
