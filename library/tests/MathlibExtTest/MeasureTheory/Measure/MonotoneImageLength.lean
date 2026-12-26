/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Measure.MonotoneImageLength

open Set Function Filter MeasureTheory MonotoneImageLength
open scoped Topology NNReal ENNReal

-- Jiří Lebl, Basic Analysis II, v6.3, §10.3, Exercise 10.3.12(c,d), p. 116.
-- https://www.jirka.org/ra/
-- The stretch is a bijection on the indicated intervals, yet takes the null Cantor set to
-- a set of positive outer length. Its image in fact has length exactly one.
example : let ψ (x : ℝ) := x + cantorFunction x
    ContinuousOn ψ (Icc 0 1) ∧ StrictMonoOn ψ (Icc 0 1) ∧ BijOn ψ (Icc 0 1) (Icc 0 2) ∧
      volume cantorSet = 0 ∧ 0 < volume (ψ '' cantorSet) := by
  intro ψ
  obtain ⟨hc, hm, hb, hv⟩ := cantor_stretch 1
  refine ⟨by simpa [ψ] using hc, by simpa [ψ] using hm, by norm_num [ψ] at hb ⊢; exact hb,
    volume_cantorSet, ?_⟩
  have he : volume (ψ '' cantorSet) = 1 := by simpa [ψ] using hv
  rw [he]; exact zero_lt_one

-- A unit jump puts a Stieltjes atom at zero; its image of the same singleton is still null.
private noncomputable def jump : StieltjesFunction ℝ where
  toFun x := if x < 0 then 0 else 1
  mono' := by intro a b hab; dsimp; split_ifs <;> linarith
  right_continuous' x := by
    by_cases hx : x < 0
    · apply ContinuousAt.continuousWithinAt
      apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hx] with y hy using ite_eq_left hy
    · apply (continuousWithinAt_const (b := (1 : ℝ))).congr
      · intro y hy; exact ite_eq_right (not_lt.mpr ((le_of_not_gt hx).trans hy))
      · exact ite_eq_right hx

example : jump.measure {0} = 1 ∧ volume (jump '' {0}) = 0 ∧
    ¬ (∀ s : Set ℝ, volume (jump '' s) = jump.measure s) := by
  have hl : leftLim jump 0 = 0 := by
    apply leftLim_eq_of_tendsto; apply EventuallyEq.tendsto
    filter_upwards [self_mem_nhdsWithin] with y hy using (ite_eq_left (show y < 0 from hy))
  have hj : jump 0 = 1 := by
    change (if (0 : ℝ) < 0 then (0 : ℝ) else 1) = 1
    simp
  refine ⟨by rw [jump.measure_singleton, hl, hj]; norm_num, by simp, ?_⟩
  intro hall
  have hc := (image_measure_iff jump).mp hall
  have he := (hc.continuousAt (x := 0)).continuousWithinAt.leftLim_eq
  rw [hl, hj] at he; norm_num at he

-- Flat regions need not be removed from the source set. The normalized staircase measure
-- assigns its full unit mass to C, despite C having zero Lebesgue measure.
example : let F : StieltjesFunction ℝ := ⟨cantorFunction, monotone_cantorFunction,
      fun _ => continuous_cantorFunction.continuousAt.continuousWithinAt⟩
    F.measure cantorSet = 1 := by
  intro F
  rw [← (image_measure_iff F).mpr continuous_cantorFunction]
  change volume (cantorFunction '' cantorSet) = 1
  rw [image_cantorFunction_cantorSet, Real.volume_Icc]; norm_num

-- The arbitrary-set clause matters: the following image of a null set is not even Lebesgue
-- measurable, but adding the identity to the staircase still preserves its outer length there.
example : ∃ s ⊆ Icc (0 : ℝ) 1, volume s = 0 ∧ ¬ NullMeasurableSet (cantorFunction '' s) volume ∧
    volume ((fun x => x + cantorFunction x) '' s) = volume (cantorFunction '' s) ∧
    volume (cantorFunction '' s) ≠ 0 := by
  obtain ⟨s, hs, _, h0, hbad⟩ := exists_null_image_cantorFunction_not_nullMeasurableSet
  refine ⟨s, hs, h0, hbad, ?_, fun hn => hbad (.of_null hn)⟩
  simpa [h0] using weighted_image continuous_id monotone_id continuous_cantorFunction
    monotone_cantorFunction 1 s
