/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.SharpRestartResidual
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.Tactic

/-!
# A balanced two-point law

One fifth of attempts require six time units; the rest need one. The mean and standard
deviation are both two. Restarting is beneficial at one, neutral at four and detrimental
at five. The tie convention matters at one, and for $0<t<1$ the mean is infinite.
-/

noncomputable section

namespace MathlibExtTest.SharpRestartResidual

open ProbabilityTheory ProbabilityTheory.SharpRestart MeasureTheory Set
open scoped ENNReal

private def μ : Measure ℝ := ENNReal.ofReal (4 / 5) • Measure.dirac 1 +
  ENNReal.ofReal (1 / 5) • Measure.dirac 6

private instance : IsProbabilityMeasure μ := by
  constructor; norm_num [μ, add_apply, smul_apply, ← ENNReal.ofReal_add]

private lemma sum_rule (f : ℝ → ℝ) : (∫ x, f x ∂μ) = (4 / 5) * f 1 + (1 / 5) * f 6 := by
  rw [μ, integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  norm_num [integral_smul_measure, smul_eq_mul]

private lemma mem_two : MemLp (fun x : ℝ ↦ x) 2 μ := by
  apply MemLp.add_measure <;> exact (memLp_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma mean : (∫ x, x ∂μ) = 2 := by rw [sum_rule]; norm_num

private lemma var : variance (fun x : ℝ ↦ x) μ = 4 := by
  rw [variance_eq_sub mem_two, mean, sum_rule]; norm_num

private lemma side : μ (Iio 0) = 0 := by
  norm_num [μ, add_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Iio]

private lemma cdf_between {t : ℝ} (lo : 1 ≤ t) (hi : t < 6) :
    μ (Iic t) = ENNReal.ofReal (4 / 5) := by
  simp [μ, add_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Iic, lo, hi.not_ge]

private lemma restarted {t : ℝ} (lo : 1 ≤ t) (hi : t < 6) :
    timerMean μ t = ENNReal.ofReal (1 + t / 4) := by
  rw [timerMean, sum_rule, cdf_between lo hi, min_eq_left lo, min_eq_right hi.le,
    ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
  congr 1; ring

example : timerMean μ (1 / 2) = ∞ ∧ timerMean μ 1 = ENNReal.ofReal (5 / 4) ∧
    timerMean μ 4 = 2 ∧ timerMean μ 5 = ENNReal.ofReal (9 / 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [timerMean, sum_rule]
    norm_num [μ, add_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Iic]
    exact ENNReal.div_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  · rw [restarted (by norm_num) (by norm_num)]; norm_num
  · rw [restarted (by norm_num) (by norm_num)]; norm_num
  · rw [restarted (by norm_num) (by norm_num)]; norm_num

example : (∫ t in Ioi 0, survivalGap μ t) = 0 ∧ survivalGap μ 1 < 0 ∧ 0 < survivalGap μ 5 := by
  have pos : 0 < (∫ x, x ∂μ) := by rw [mean]; norm_num
  have cmp := fun (t : ℝ) (ht : 0 < t) ↦
    timerMean_compare μ side (mem_two.integrable one_le_two) pos ht
  refine ⟨?_, (cmp 1 (by norm_num)).1.mp ?_, (cmp 5 (by norm_num)).2.mp ?_⟩
  · rw [(signed_area μ side mem_two pos).2, mean, var]; norm_num
  · rw [restarted (by norm_num) (by norm_num), mean,
      ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num
  · rw [restarted (by norm_num) (by norm_num), mean,
      ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num

-- The implications are applied to all positive timers of a genuine exponential law.
example {r : ℝ} (hr : 0 < r) (t : ℝ) (ht : 0 < t) :
    timerMean (expMeasure r) t = ENNReal.ofReal r⁻¹ := by
  let _ := isProbabilityMeasure_expMeasure hr
  have hs : expMeasure r (Iio 0) = 0 := by
    have h : ∀ᵐ x ∂expMeasure r, 0 ≤ x := ae_nonneg_gammaMeasure 1 r
    rw [ae_iff] at h; simpa [not_le, Iio] using h
  have pos : 0 < (∫ x, x ∂expMeasure r) := (integral_id_expMeasure hr).symm ▸ inv_pos.mpr hr
  have H := (all_timers_neutral_iff (expMeasure r) hs (integrable_id_expMeasure hr) pos).mpr
    (by rw [integral_id_expMeasure hr, inv_inv]) t ht
  simpa only [integral_id_expMeasure hr] using H

-- Atoms do not reduce the strict crossings to isolated timer values.
example : (∃ a > 0, ∃ b > a, ∀ t ∈ Ico a b, timerMean μ t < 2) ∧
    (∃ c > 0, ∃ d > c, ∀ t ∈ Ico c d, 2 < timerMean μ t) := by
  have pos : 0 < (∫ x, x ∂μ) := by rw [mean]; norm_num
  have ne : μ ≠ expMeasure (∫ x, x ∂μ)⁻¹ := by
    intro e
    have h := (all_timers_neutral_iff μ side (mem_two.integrable one_le_two) pos).mpr e 1
      zero_lt_one
    rw [restarted (by norm_num) (by norm_num), mean] at h; norm_num at h
  simpa [mean] using balanced_crossings μ side mem_two pos (by rw [var, mean]; norm_num) ne


-- With a deterministic duration, worsening can occur only at an infeasible timer.
example {t : ℝ} (ht : 0 < t) : timerMean (Measure.dirac 2) t =
    if t < 2 then ∞ else 2 := by
  rw [timerMean, integral_dirac, Measure.dirac_apply' _ measurableSet_Iic]
  by_cases h : t < 2
  · simp [h, h.not_ge, min_eq_right h.le, ENNReal.div_zero (ENNReal.ofReal_pos.mpr ht).ne']
  · simp [h, le_of_not_gt h]

-- The independent-attempt realization, including an atom exactly at the timer.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (X : ℕ → Ω → ℝ)
    (hX : iIndepFun X P) (hμ : ∀ i, MeasurePreserving (X i) P μ) :
    (∫⁻ ω, elapsed X 1 ω ∂P) = ENNReal.ofReal (5 / 4) := by
  rw [lintegral_elapsed μ side X hX hμ zero_lt_one, restarted (by norm_num) (by norm_num)]
  norm_num

-- No attempt succeeds in either trace. The zero timer charges nothing, whereas a positive
-- timer accumulates a positive cost on each of infinitely many attempts.
example : elapsed (fun _ (_ : Unit) ↦ (2 : ℝ)) 0 () = 0 ∧
    elapsed (fun _ (_ : Unit) ↦ (2 : ℝ)) 1 () = ∞ := by
  constructor <;> simp [elapsed]

end MathlibExtTest.SharpRestartResidual
