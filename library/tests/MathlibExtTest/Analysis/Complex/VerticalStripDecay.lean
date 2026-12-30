/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.VerticalStripDecay

open Complex Set

-- A simple pole strictly inside the strip, including both signs of the height.
example : ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℂ, s.re ∈ Icc (1 / 2) 2 → 1 ≤ |s.im| →
    ‖(s - 1)⁻¹‖ ≤ D / |s.im| ^ (1 / 4 : ℝ) := by
  have h (s : ℂ) : |s.im| ≤ ‖s - 1‖ := by simpa using abs_im_le_norm (s - 1)
  refine PhragmenLindelof.exists_norm_le_div_rpow_of_pole (G := fun _ => 1)
    (d := 1) (B := 1) (C := 1) (U := 1) (A := 0) (by norm_num) (by norm_num)
    (fun _ _ => differentiableAt_const _) (fun _ _ => by simp) ?_ ?_
  · intro s _ ht
    simp only [norm_inv, Real.rpow_zero, one_mul]
    exact inv_le_one_of_one_le₀ (ht.trans (h s))
  · intro s _ ht
    have hn := ht.trans (h s)
    rw [norm_inv, inv_pow, mul_inv_le_iff₀ (by positivity), one_mul]
    exact (h s).trans (le_self_pow₀ hn (by decide))
