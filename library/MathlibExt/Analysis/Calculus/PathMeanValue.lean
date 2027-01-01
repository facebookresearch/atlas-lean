/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Endpoint displacement of a continuously differentiable path

We bound the displacement by the mean value inequality and the supremum of the speed on the
closed interval. Only continuous differentiability on the closed interval itself is used; the
speed at an endpoint is the ordinary two-sided derivative there (zero where it does not exist),
and the interior bound extends to the endpoints by continuity of the one-sided derivative.
-/

open Set

/-- If a path `g` in a real normed space is continuously differentiable on `[a, b]`, where
`a ≤ b`, the norm of its displacement from `a` to `b` is at most `b - a` times the supremum of
`‖deriv g t‖` over the closed interval. Neither completeness of the target nor differentiability
on a larger open interval is needed. The cited setting, a path in a Banach space that is
continuously differentiable on an open interval `(u, v)` containing `[a, b]`, is the special case
(apply the theorem to `hg.mono hsub`).

Source: [J. K. Hunter and B. Nachtergaele, *Applied Analysis*
(§13.2, Theorem 13.4, p. 385)][hunter2001applied] (not read; unverified) -/
public theorem ContDiffOn.norm_sub_le_mul_sSup_norm_deriv
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : ℝ → Y} {a b : ℝ} (hg : ContDiffOn ℝ 1 g (Icc a b)) (hab : a ≤ b) :
    ‖g b - g a‖ ≤ (b - a) * sSup ((fun t => ‖deriv g t‖) '' Icc a b) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  set D := derivWithin g (Icc a b)
  have hDc : ContinuousOn D (Icc a b) := hg.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hDc
  have hint : ∀ t ∈ Ioo a b, deriv g t = D t := fun t ht =>
    (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm
  have hbdd : BddAbove ((fun t => ‖deriv g t‖) '' Icc a b) := by
    refine ⟨max C (max ‖deriv g a‖ ‖deriv g b‖), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | h1
    · exact (le_max_left _ _).trans (le_max_right _ _)
    rcases ht.2.eq_or_lt with rfl | h2
    · exact (le_max_right _ _).trans (le_max_right _ _)
    change ‖deriv g t‖ ≤ _
    rw [hint t ⟨h1, h2⟩]
    exact (hC t ht).trans (le_max_left _ _)
  set M := sSup ((fun t => ‖deriv g t‖) '' Icc a b)
  have hIoo : ∀ t ∈ Ioo a b, ‖D t‖ ≤ M := fun t ht => by
    rw [← hint t ht]; exact le_csSup hbdd ⟨t, Ioo_subset_Icc_self ht, rfl⟩
  have hIcc : ∀ t ∈ Icc a b, ‖D t‖ ≤ M := by
    intro t ht
    have hcl : t ∈ closure (Ioo a b) := by rw [closure_Ioo hlt.ne]; exact ht
    exact ContinuousWithinAt.closure_le hcl ((hDc.norm t ht).mono Ioo_subset_Icc_self)
      continuousWithinAt_const hIoo
  have h := norm_image_sub_le_of_norm_deriv_le_segment (hg.differentiableOn one_ne_zero)
    (fun t ht => hIcc t (Ico_subset_Icc_self ht)) b ⟨hab, le_rfl⟩
  rw [mul_comm]; exact h
