/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.Uniform.SmoothedSeries

open PerronKernel

#print axioms PerronKernel.smoothed_series

example (f : ℕ → ℝ) (hf : f 0 = 0) : firstMean f 2 = f 1 / 2 := by
  norm_num [firstMean, Finset.sum_range_succ, hf]
  ring
