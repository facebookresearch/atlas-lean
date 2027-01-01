/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.Uniform.ShiftedIntegral

open PerronKernel

#print axioms PerronKernel.shift_riesz
#print axioms PerronKernel.pole_riesz

example {x T : ℝ} (hx : 1 ≤ x) (ht : 4 ≤ T) :
    ‖vertical (riesz x) 2 T‖ ≤ 2 * x ^ (1/2 : ℝ) * Real.pi + 8 * x ^ (2 : ℝ) / T^2 := by
  simpa only [mul_one, one_mul] using shift_riesz (F := fun _ ↦ 1) hx le_rfl
    (by norm_num : (1/2 : ℝ) ≤ 2) le_rfl ht (M := 1) zero_le_one
    (fun _ _ _ _ ↦ ⟨differentiableAt_const _, by simp⟩)
