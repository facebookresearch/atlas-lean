/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CyclicWindowPrecisionKernel
import Mathlib.Tactic

/-! # Precision of cyclic window sampling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, numerical means, p. 24; §3.5.4, variance of sums, pp. 68–69. Vadhan analyzes sample averages and their variance. The cyclic window overlap model and its optimal weights are proved here. -/

open MathlibExt.Probability.CyclicWindowPrecisionKernel
namespace CyclicWindowPrecisionKernelTest
example : cover 2 (fun _ : ZMod 3 ↦ (1/3:ℝ)) 0=2/3 := by norm_num [cover,Finset.sum_range_succ]
end CyclicWindowPrecisionKernelTest
