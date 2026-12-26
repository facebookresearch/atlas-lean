/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FirstSuccessTotalVariation
import MathlibExt.Probability.TotalVariationMixture
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.NormNum

open MeasureTheory Set
open scoped ENNReal unitInterval
open MathlibExt.Probability MathlibExt.Probability.TotalVariationDistance

namespace MathlibExtTest.Probability.FirstSuccessTotalVariation

private noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩
private noncomputable def quarter : I := ⟨1 / 4, by norm_num, by norm_num⟩

private noncomputable def fairAttempt : Measure (Unit ⊕ Bool) :=
  unitInterval.toNNReal half • Measure.dirac (Sum.inl ()) +
    unitInterval.toNNReal (σ half) • Measure.dirac (Sum.inr true)

private instance : IsProbabilityMeasure fairAttempt := by
  unfold fairAttempt
  infer_instance

private lemma measurableSet_failure : MeasurableSet ({Sum.inl ()} : Set (Unit ⊕ Bool)) := by
  rw [← image_singleton]
  exact (MeasurableSet.singleton ()).inl_image

private lemma fairAttempt_success (s : Set Bool) (hs : MeasurableSet s) :
    fairAttempt (Sum.inr '' s) = (ENNReal.ofReal (1 / 2) • Measure.dirac true) s := by
  classical
  by_cases ht : true ∈ s <;>
    norm_num [fairAttempt, ENNReal.smul_def, ENNReal.coe_nnreal_eq, unitInterval.coe_symm_eq,
      half, smul_apply, Measure.dirac_apply' _ hs.inr_image, Measure.dirac_apply' _ hs,
      Set.indicator, ht]

private lemma fairAttempt_failure : fairAttempt {Sum.inl ()} = ENNReal.ofReal (1 / 2) := by
  classical
  norm_num [fairAttempt, ENNReal.smul_def, ENNReal.coe_nnreal_eq, half, smul_apply,
    Measure.dirac_apply' _ measurableSet_failure, Set.indicator]

-- The four fair coin pairs have equal weight. Only failure/failure returns false.
-- Compute the law from the two retry steps, independently of the distance theorem.
private lemma fairAttempt_two : firstSuccessLaw fairAttempt false 2 =
    unitInterval.toNNReal (σ quarter) • Measure.dirac true +
      unitInterval.toNNReal quarter • Measure.dirac false := by
  ext s hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [firstSuccessLaw_succ_apply fairAttempt false 1 hs,
    firstSuccessLaw_succ_apply fairAttempt false 0 hs, firstSuccessLaw_zero,
    fairAttempt_success s hs, fairAttempt_failure]
  classical
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;>
    norm_num [ENNReal.smul_def, ENNReal.coe_nnreal_eq, unitInterval.coe_symm_eq, quarter,
      smul_apply, Measure.dirac_apply' _ hs, Set.indicator, ht, hf, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal]
  all_goals
    repeat first
    | rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    | rw [ENNReal.toReal_mul]
    norm_num [ENNReal.toReal_ofReal]

private lemma fairAttempt_two_distance :
    totalVariationDist (firstSuccessLaw fairAttempt false 2) (Measure.dirac true) = 1 / 4 := by
  simp only [fairAttempt_two]
  rw [totalVariationDist_mixture_left (Measure.dirac true) (Measure.dirac false) quarter]
  norm_num [totalVariationDist_dirac, quarter]

-- The `m = 2`, `n = 1` corollary holds for the exact hand-computed distance.
example : totalVariationDist (firstSuccessLaw fairAttempt false 2) (Measure.dirac true) ≤
    Real.exp (-1) := by
  rw [fairAttempt_two_distance]
  have h : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
      Real.one_sub_le_exp_neg (1 / 2)
  have hsq := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) h 2
  rw [← Real.exp_nat_mul] at hsq
  norm_num at hsq
  exact hsq

-- An empty budget returns the fallback, even for a surely successful attempt law.
example : totalVariationDist (firstSuccessLaw (Measure.dirac (Sum.inr true)) false 0)
    (Measure.dirac true) = 1 := by
  simp [totalVariationDist_dirac]

-- Success probability zero: a second failing draw cannot change the output.
example : totalVariationDist (firstSuccessLaw (Measure.dirac (Sum.inl ())) false 2)
    (Measure.dirac true) = 1 := by
  have hlaw : firstSuccessLaw (Measure.dirac (Sum.inl ())) false 2 = Measure.dirac false := by
    ext s hs
    rw [firstSuccessLaw_succ_apply (Measure.dirac (Sum.inl ())) false 1 hs,
      firstSuccessLaw_succ_apply (Measure.dirac (Sum.inl ())) false 0 hs, firstSuccessLaw_zero]
    classical
    simp [Measure.dirac_apply' _ hs.inr_image, Set.indicator]
  simp [hlaw, totalVariationDist_dirac]

-- Success probability one: the first draw returns true, not the fallback.
example : totalVariationDist (firstSuccessLaw (Measure.dirac (Sum.inr true)) false 1)
    (Measure.dirac true) = 0 := by
  have hlaw : firstSuccessLaw (Measure.dirac (Sum.inr true)) false 1 = Measure.dirac true := by
    ext s hs
    rw [firstSuccessLaw_succ_apply (Measure.dirac (Sum.inr true)) false 0 hs, firstSuccessLaw_zero]
    classical
    simp [Measure.dirac_apply' _ hs.inr_image, Measure.dirac_apply' _ measurableSet_failure,
      Set.indicator]
  simp [hlaw, totalVariationDist_self]

-- Client of both public bounds for a two-element challenge set.
example (k n : ℕ) :
    totalVariationDist (firstSuccessLaw fairAttempt false k) (Measure.dirac true) ≤ (1 / 2) ^ k ∧
    totalVariationDist (firstSuccessLaw fairAttempt false (n * 2)) (Measure.dirac true) ≤
      Real.exp (-(n : ℝ)) := by
  have hsuccess : fairAttempt.comap Sum.inr = ENNReal.ofReal (1 / 2) • Measure.dirac true := by
    ext s hs
    rw [Measure.comap_apply _ Sum.inr_injective (fun _ ht => ht.inr_image) _ hs]
    exact fairAttempt_success s hs
  obtain ⟨hpow, hexp⟩ := totalVariationDist_firstSuccessLaw_le fairAttempt (Measure.dirac true)
    (1 / 2) half.2 false hsuccess
  exact ⟨by simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hpow k,
    hexp 2 n (by decide) (by norm_num)⟩

end MathlibExtTest.Probability.FirstSuccessTotalVariation
