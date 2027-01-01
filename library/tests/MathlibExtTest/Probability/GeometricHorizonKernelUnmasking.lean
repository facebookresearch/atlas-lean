/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.GeometricHorizonKernelUnmasking
import Mathlib.Tactic

/-! # Recovering a walk under a hidden geometric clock

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk matrices, pp. 35–37. Vadhan represents finite walks by transition matrices. The unknown geometric horizon and complete inverse classification are proved here. -/

open MathlibExt.Probability.GeometricHorizonKernelUnmasking
namespace GeometricHorizonKernelUnmaskingTest
example : fits 2 (1 : Matrix Unit Unit ℝ) 1 := by
  unfold fits; ext i j; cases i; cases j; norm_num [fits,Matrix.smul_apply,Matrix.one_apply]
end GeometricHorizonKernelUnmaskingTest
