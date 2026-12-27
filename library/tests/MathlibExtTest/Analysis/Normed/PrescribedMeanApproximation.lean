/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Normed.PrescribedMeanApproximation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set MeasureTheory ContinuousMap PrescribedMeanApproximation
open scoped unitInterval

-- Lebl II, Exercises 8.1.4 and 8.1.16: the two fibers on [0,1] have different linear geometry.
example : (∃ V : Submodule ℝ C(I, ℝ), (V : Set C(I, ℝ)) = {f | (∫ x, f x) = 0}) ∧
    Convex ℝ {f : C(I, ℝ) | (∫ x, f x) = 1} ∧
      ¬ ∃ V : Submodule ℝ C(I, ℝ), (V : Set C(I, ℝ)) = {f | (∫ x, f x) = 1} := by
  refine ⟨(fixed_mean_geometry (volume : Measure I) 0).2.2.mpr rfl,
    (fixed_mean_geometry (volume : Measure I) 1).2.1, fun h => (one_ne_zero : (1 : ℝ) ≠ 0) ?_⟩
  exact (fixed_mean_geometry (volume : Measure I) 1).2.2.mp h

private theorem open_pos : (volume : Measure I).IsOpenPosMeasure := by
  constructor; intro U hU hne
  obtain ⟨a, b, hab, hs⟩ := hU.exists_Ioo_subset hne
  have hp : 0 < volume (Ioo a b) := by
    rw [unitInterval.volume_Ioo, ENNReal.ofReal_pos]; exact sub_pos.mpr hab
  exact (hp.trans_le (measure_mono hs)).ne'

-- The unique best zero-mean approximation to x has uniform error 1/2.
example : let f : C(I, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
    ∃! g : C(I, ℝ), (∫ x, g x) = 0 ∧ dist f g = 1 / 2 := by
  intro f
  let : (volume : Measure I).IsOpenPosMeasure := open_pos
  have hf : (∫ x, f x) = 1 / 2 := by
    change (∫ x : I, (x : ℝ)) = _
    calc (∫ x : I, (x : ℝ)) = ∫ x in Icc (0 : ℝ) 1, x :=
           integral_subtype measurableSet_Icc (fun x : ℝ => x)
         _ = _ := by
           rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
           norm_num
  obtain ⟨hmean, -, heq⟩ := unique_nearest volume f 0
  refine ⟨_, ⟨hmean, (((heq _ hmean).2).mpr rfl).trans (by rw [hf]; norm_num)⟩,
    fun g hg => ?_⟩
  apply ((heq g hg.1).2).mp
  rw [hg.2, hf]; norm_num

-- A bound of two is valid, but even 3/2 fails uniformly.
example : (∀ f : C(I, ℝ), ‖f - const I (∫ x, f x)‖ ≤ 2 * ‖f‖) ∧
    ¬ (∀ f : C(I, ℝ), ‖f - const I (∫ x, f x)‖ ≤ (3 / 2) * ‖f‖) := by
  refine ⟨isLeast_centering_bound.1, fun h => ?_⟩
  have H : (2 : ℝ) ≤ 3 / 2 := isLeast_centering_bound.2 h
  norm_num at H
