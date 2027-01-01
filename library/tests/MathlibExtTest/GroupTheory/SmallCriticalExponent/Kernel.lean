/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SmallCriticalExponent.Kernel

open MathlibExt.OrbitPotential

-- A transverse direction has negative curvature, but an axial direction can have positive
-- curvature. Both computations use the boundary of the parameter ball or its center.
example : fderiv ℝ (fderiv ℝ (kernel (1 : ℝ))) 0 1 1 = 1 / 4 := by
  rw [kernel_second (by simp) (by simp)]
  norm_num [Real.inner_apply]

example : fderiv ℝ (fderiv ℝ (kernel (0 : ℝ))) 0 1 1 = -(1 / 2) := by
  rw [kernel_second (by simp) (by simp)]
  simp
