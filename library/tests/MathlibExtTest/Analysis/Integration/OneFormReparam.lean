/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import MathlibExt.Analysis.Integration.OneFormReparam

open Set OneFormReparam

private def clock : Path (0 : ℝ) 1 := Path.ofLine (f := fun t => t ^ 2)
  (by fun_prop) (by norm_num) (by norm_num)

private lemma clock_apply {t : ℝ} (ht : t ∈ Icc 0 1) : clock.extend t = t ^ 2 :=
  clock.extend_apply ht

private lemma clock_smooth : clock.IsPiecewiseC1 :=
  Path.IsPiecewiseC1.of_contDiffOn <|
    ((contDiff_id : ContDiff ℝ 1 (id : ℝ → ℝ)).pow 2).contDiffOn.congr
      (fun _ ht => clock_apply ht)

private lemma clock_incr : StrictMonoOn clock.extend (Icc 0 1) := by
  intro s hs t ht hst
  rw [clock_apply hs, clock_apply ht]
  nlinarith only [mul_pos (sub_pos.mpr hst) (show 0 < t+s by linarith [hs.1])]

private lemma clock_mem {t : ℝ} (ht : t ∈ Icc 0 1) : clock.extend t ∈ Icc (0 : ℝ) 1 := by
  rw [clock_apply ht]
  exact ⟨sq_nonneg _, by nlinarith [ht.1, ht.2, mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]⟩

private lemma segment_id {t : ℝ} (ht : t ∈ Icc 0 1) : (Path.segment (0 : ℝ) 1).extend t = t := by
  rw [Path.extend_apply _ ht, Path.segment_apply]; simp [AffineMap.lineMap_apply]

-- An out-and-back path with a genuine corner still has finitely many interior singularities.
example : {t ∈ Ioo (0 : ℝ) 1 | ¬DifferentiableAt ℝ
    ((Path.segment (0 : ℝ) 1).trans (Path.segment 1 0)).extend t}.Finite :=
  finite_interior_nondifferentiability
    ((Path.isPiecewiseC1_segment _ _).trans (Path.isPiecewiseC1_segment _ _))

-- A nonlinear clock whose speed vanishes at zero retains a nonzero integral.
example : curveIntegral (fun _ : ℝ => ContinuousLinearMap.id ℝ ℝ) clock = 1 := by
  rw [curveIntegral_of_increasing _ (Path.isPiecewiseC1_segment (0 : ℝ) 1) clock_smooth clock_incr
    (fun _ ht => (segment_id (clock_mem (Ioo_subset_Icc_self ht))).symm),
    curveIntegral_segment_const]
  norm_num

-- Running the nonlinear clock backwards reverses the sign rather than just the speed.
example : curveIntegral (fun _ : ℝ => ContinuousLinearMap.id ℝ ℝ) clock.symm = -1 := by
  have hf {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 := by
    exact ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have hm : StrictAntiOn clock.symm.extend (Icc 0 1) := fun s hs t ht hst => by
    rw [Path.extend_symm_apply, Path.extend_symm_apply]
    exact clock_incr (hf ht) (hf hs) (sub_lt_sub_left hst _)
  rw [curveIntegral_of_decreasing _ (Path.isPiecewiseC1_segment (0 : ℝ) 1) clock_smooth.symm hm
    (fun _ ht => by simpa only [Function.comp_apply, Path.extend_symm_apply] using
      (segment_id (clock_mem (hf (Ioo_subset_Icc_self ht)))).symm),
    curveIntegral_segment_const]
  norm_num
