/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.FirstFinishedAnswers
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for keeping the answers that finish first

In the tests under the uniform law, answers are their own lengths, uniform on `[0, 1]`, and the
reward is the length unless said otherwise.

* The mean over the kept answers, averaged over the samples: `1/3` for one of two, `3/10` for two of
  four, `65/258` for sixty-four of one hundred and twenty-eight, against the mean `1/2`.
* Each of two answers is kept with probability `1/2` on average when one is kept.
* Keeping all answers: the expected mean length of all three answers is `1/2`.
* Constant reward: keeping two of four answers gives the expected mean reward `5` when every reward
  is `5`, by the two comparison inequalities.
* For one of two, the probability of being kept is positive almost everywhere, and the weighted sum
  of the kept lengths has mean `1`.
* Ties: of two answers of equal length both are kept when `n = 1`, so with unit rewards the sum and
  the sum divided by `n` are both `2`.
-/

open MeasureTheory ProbabilityTheory StatMech.Probability

open Cslib.MachineLearning.VerifiableRewards.FirstFinishedAnswers

namespace CSLibExtTest.MachineLearning.VerifiableRewards.FirstFinishedAnswers

private theorem unif_map : unitMeasure.map id = volume.restrict (Set.Icc 0 1) := Measure.map_id

private theorem integrable_id_unif : Integrable (fun x : ℝ ↦ x) unitMeasure :=
  continuous_id.integrableOn_Icc

private theorem cond_id (h : ℝ → ℝ) (_ : Measurable h) (_ : ∃ D, ∀ t, |h t| ≤ D) :
    ∫ x, h (id x) * x ∂unitMeasure = ∫ x, h (id x) * id x ∂unitMeasure := rfl

private theorem ties_unif : ∀ t : ℝ, unitMeasure {x | id x = t} = 0 := fun t ↦ by
  change (volume.restrict (Set.Icc (0 : ℝ) 1)) {t} = 0
  rw [Measure.restrict_apply (measurableSet_singleton t)]
  exact measure_mono_null Set.inter_subset_left (Real.volume_singleton)

private theorem integral_id_unif : ∫ x, x ∂unitMeasure = 1 / 2 := by
  change ∫ x in Set.Icc (0 : ℝ) 1, x = 1 / 2
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

/-! ### The uniform example -/

-- The faster of two answers: its mean length, averaged over the samples, is `1/3`, not `1/2`.
example : ∫ ω, keptMean id 1 (fun x ↦ x) ω ∂(Measure.pi fun _ : Fin 2 ↦ unitMeasure) = 1 / 3 := by
  have h := (integral_keptMean_uniform (N := 2) (n := 1) measurable_id unif_map le_rfl
    (by norm_num) integrable_id_unif cond_id).1
  rw [h]
  norm_num

-- Two of four: `3/10`.
example : ∫ ω, keptMean id 2 (fun x ↦ x) ω ∂(Measure.pi fun _ : Fin 4 ↦ unitMeasure) = 3 / 10 := by
  have h := (integral_keptMean_uniform (N := 4) (n := 2) measurable_id unif_map (by norm_num)
    (by norm_num) integrable_id_unif cond_id).1
  rw [h]
  norm_num

-- Sixty-four of one hundred and twenty-eight: `65/258`, about `0.25` instead of `1/2`.
example : ∫ ω, keptMean id 64 (fun x ↦ x) ω ∂(Measure.pi fun _ : Fin 128 ↦ unitMeasure) = 65 / 258 ∧
    ∫ x, x ∂unitMeasure = 1 / 2 := by
  have h := integral_keptMean_uniform (N := 128) (n := 64) measurable_id unif_map (by norm_num)
    (by norm_num) integrable_id_unif cond_id
  refine ⟨?_, h.2⟩
  rw [h.1]
  norm_num

-- An answer is kept with probability `1/2` on average for one of two.
example : ∫ x, keepProb unitMeasure id 2 1 (id x) ∂unitMeasure = 1 / 2 := by
  rw [integral_keepProb measurable_id ties_unif (by norm_num)]
  norm_num

/-! ### Keeping all answers, and constant rewards -/

-- Keeping all three answers gives the true mean `1/2`.
example : ∫ ω, keptMean id 3 (fun x ↦ x) ω ∂(Measure.pi fun _ : Fin 3 ↦ unitMeasure) = 1 / 2 := by
  rw [integral_keptMean_self measurable_id (by norm_num) integrable_id_unif, integral_id_unif]

-- A constant reward `5` is measured exactly: the inequality in both directions.
example : ∫ ω, keptMean id 2 (fun x ↦ (fun _ ↦ (5 : ℝ)) (id x)) ω
    ∂(Measure.pi fun _ : Fin 4 ↦ unitMeasure) = 5 := by
  have h1 := integral_keptMean_le_of_monotone (N := 4) (n := 2) (ν := unitMeasure) measurable_id
    ties_unif (by norm_num) (by norm_num) (g := fun _ ↦ (5 : ℝ)) measurable_const (C := 5)
    (fun _ ↦ by norm_num) monotone_const
  have h2 := integral_le_integral_keptMean (N := 4) (n := 2) (ν := unitMeasure) measurable_id
    ties_unif (by norm_num) (by norm_num) (φ := fun x ↦ (fun _ ↦ (5 : ℝ)) (id x))
    (integrable_const _) (m := fun _ ↦ (5 : ℝ)) measurable_const (C := 5)
    (fun _ ↦ by norm_num) antitone_const fun _ _ _ ↦ rfl
  have h3 : ∫ x, (fun _ ↦ (5 : ℝ)) (id x) ∂unitMeasure = 5 := by simp
  rw [h3] at h1 h2
  linarith

/-! ### Correcting by the weights -/

-- For one of two the probability of being kept is positive almost everywhere, and the
-- corrected sum of the lengths of the kept answers has mean `2 ⋅ (1/2) = 1`.
example : ∫ ω, keptSum id 1 (fun x ↦ x / keepProb unitMeasure id 2 1 (id x)) ω
    ∂(Measure.pi fun _ : Fin 2 ↦ unitMeasure) = 1 := by
  have hpos : ∀ᵐ x ∂unitMeasure, 0 < keepProb unitMeasure id 2 1 (id x) := by
    have hres : unitMeasure = volume.restrict (Set.Ico 0 1) :=
      Measure.restrict_congr_set Ico_ae_eq_Icc.symm
    have hmem : ∀ᵐ x ∂unitMeasure, x ∈ Set.Ico (0 : ℝ) 1 := by
      rw [hres]
      exact ae_restrict_mem measurableSet_Ico
    filter_upwards [hmem] with x hx
    refine keepProb_pos le_rfl ?_
    have h2 : Set.Iio x ∩ Set.Icc 0 1 = Set.Ico 0 x := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
      constructor
      · rintro ⟨hyx, hy0, _⟩
        exact ⟨hy0, hyx⟩
      · rintro ⟨hy0, hyx⟩
        exact ⟨hyx, hy0, by linarith [hx.2]⟩
    have : shorterProb unitMeasure id x = x := by
      rw [shorterProb, measureReal_def]
      change ((volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Iio x)).toReal = x
      rw [Measure.restrict_apply measurableSet_Iio, h2, Real.volume_Ico,
        ENNReal.toReal_ofReal (by linarith [hx.1])]
      ring
    change shorterProb unitMeasure id x < 1
    rw [this]
    exact hx.2
  rw [(integral_keptSum_div_keepProb measurable_id integrable_id_unif hpos).2, integral_id_unif]
  norm_num

/-! ### Ties -/

-- Two answers of equal length and `n = 1`: both are kept, and the sum is still divided by `1`.
example : keptSum (fun _ : Unit ↦ (0 : ℝ)) 1 (fun _ ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ ()) = 2 ∧
    keptMean (fun _ : Unit ↦ (0 : ℝ)) 1 (fun _ ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ ()) = 2 := by
  constructor <;> norm_num [keptMean, keptSum, shorterCount]

end CSLibExtTest.MachineLearning.VerifiableRewards.FirstFinishedAnswers
