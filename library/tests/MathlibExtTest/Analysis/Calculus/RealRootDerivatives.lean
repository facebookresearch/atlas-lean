/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.RealRootDerivatives

open Real

-- The fourth-root branch selects -2 at 16; its value satisfies both defining conditions.
example : let y := -((16 : ℝ) ^ (4 : ℝ)⁻¹)
    y = -2 ∧ y < 0 ∧ y ^ 4 = 16 := by
  have h := (negative_even_root_and_derivative (n := 4) (by decide) (by decide)
    (x := 16) (by norm_num)).1
  exact ⟨((h (-2)).mp (by norm_num)).symm, (h _).mpr rfl⟩

-- This branch decreases at one, unlike the positive square root.
example : HasDerivAt (fun x : ℝ => -(x ^ (2 : ℝ)⁻¹)) (-1 / 2) 1 := by
  simpa [div_eq_mul_inv] using (negative_even_root_and_derivative (n := 2) (by decide) (by decide)
    (x := 1) zero_lt_one).2

-- The real cube root has derivative 1/12 at -8, but no derivative at zero.
example : ∃ g : ℝ → ℝ, g (-8) = -2 ∧ HasDerivAt g (1 / 12) (-8) ∧
    ¬ DifferentiableAt ℝ g 0 := by
  obtain ⟨g, heq, hd, hzero⟩ := odd_root_and_derivative (n := 3) (by decide) le_rfl
  have hg := ((heq (-8) (-2)).mp (by norm_num)).symm
  refine ⟨g, hg, ?_, hzero⟩
  have h := hd (-8) (by norm_num)
  norm_num [hg] at h ⊢
  exact h
