/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.EnergyPrimitive

open Set MeasureTheory MathlibExt.Analysis.SymmetricEnergy
open scoped RealInnerProductSpace

example {X Y : ℝ → ℝ} (hX : ContinuousOn X (Icc 0 1)) (hy : IntegrableOn Y (Ioo 0 1))
    (hx : ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1, X t - X s = ∫ r in s..t, Y r) :
    X 1 ^ 2 - X 0 ^ 2 = ∫ r in Ioo 0 1, 2 * (X r * Y r) := by
  simpa [Real.inner_apply, sq, mul_comm] using bounded_energy zero_lt_one hX hy hx
    (ContinuousLinearMap.id ℝ ℝ) (fun x y => real_inner_comm y x) (right_mem_Icc.mpr zero_le_one)
