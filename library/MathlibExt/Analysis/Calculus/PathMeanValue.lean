/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Endpoint displacement of a continuously differentiable path

We integrate the velocity and bound its norm by the supremum of the speed on the closed
interval. Taking the derivative on the surrounding open interval includes both endpoint speeds.
-/

open Set

/-- If a path `g` in a real Banach space is continuously differentiable on an open interval
`(u, v)` containing `[a, b]`, where `a ≤ b`, the norm of its displacement from `a` to `b`
is at most `b - a` times the supremum of `‖deriv g t‖` over the whole closed interval.

Source: [J. K. Hunter and B. Nachtergaele, *Applied Analysis*
(§13.2, Theorem 13.4, p. 385)][hunter2001applied] (not read; unverified) -/
public theorem ContDiffOn.norm_sub_le_mul_sSup_norm_deriv
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {g : ℝ → Y} {a b u v : ℝ} (hg : ContDiffOn ℝ 1 g (Ioo u v)) (hab : a ≤ b)
    (hsub : Icc a b ⊆ Ioo u v) :
    ‖g b - g a‖ ≤ (b - a) * sSup ((fun t => ‖deriv g t‖) '' Icc a b) := by
  have hc := (hg.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hsub
  rw [← intervalIntegral.integral_deriv_of_contDiffOn_Icc (hg.mono hsub) hab,
    mul_comm, ← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [uIoc_of_le hab] at ht
  exact hc.norm.le_sSup_image_Icc (Ioc_subset_Icc_self ht)
