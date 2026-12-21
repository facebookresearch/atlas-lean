/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.FlatLittlewood.SineKernel

open MathlibExt.Analysis.FlatLittlewood

-- `D_1(0) = 2 cos 0 = 2`.
example : oddKernel 1 0 = 2 := by
  rw [oddKernel, show oddRange 1 = {1} by decide, Finset.sum_singleton]
  simp

-- `D_n(0) = 2n`: each of the `n` odd frequencies contributes `2`.
example (n : ℕ) : oddKernel n 0 = 2 * n := by
  rw [oddKernel, sum_oddRange]
  simp [mul_comm]
