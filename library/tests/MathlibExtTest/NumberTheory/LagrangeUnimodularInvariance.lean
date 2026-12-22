/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LagrangeUnimodularInvariance

open MetaMathlibExt

-- Inversion reverses orientation (determinant −1).
example {x : ℝ} (hx : Irrational x) :
    nLagrangeApproximability 1 x⁻¹ = nLagrangeApproximability 1 x := by
  simpa only [Int.cast_zero,Int.cast_one,zero_mul,zero_add,one_mul,add_zero,one_div] using
    lagrange_value_unimodular hx 0 1 1 0 (by decide)
