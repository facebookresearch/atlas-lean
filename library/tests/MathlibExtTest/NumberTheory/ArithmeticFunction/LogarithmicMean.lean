/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.LogarithmicMean

open ArithmeticFunction Finset Filter
open scoped Topology

-- The ordinary mean of the constant-one function is one, so its harmonic average has mean one.
example : Tendsto (fun x : ℝ ↦ (∑ i ∈ range ⌊x⌋₊, (1 : ℂ) / (i + 1)) / (Real.log x : ℂ))
    atTop (𝓝 1) := by
  apply tendsto_logarithmicMean_of_tendsto_mean (fun _ ↦ 1)
  simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_nat_floor_div_atTop (R := ℝ))
