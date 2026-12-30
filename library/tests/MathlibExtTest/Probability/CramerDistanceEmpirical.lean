/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CramerDistanceEmpirical
import Mathlib.Tactic

/-!
# Tests for the Cramér distance to an empirical law

* For a point mass `P = δ_a` the extra term `∫ F_P (1 - F_P)` is `0`.
* For the Bernoulli law with parameter `1/2` the extra term is `1/4`; with one sample, the expected
  squared Cramér distance from `δ_X` to any law `Q` is the squared Cramér distance from `P` to `Q`
  plus `1/4`.
* The Bernoulli counterexample at `p = 1/4`: the expected 1-Wasserstein distance to one sample is
  `1/4` at `q = 0` and `3/8` at `q = 1/4`, so it prefers `q = 0`, while the 1-Wasserstein distance
  to `P` is `0` at `q = 1/4`.
-/

open MeasureTheory Set ProbabilityTheory MathlibExt.Probability.CramerDistance
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open scoped ENNReal

namespace MathlibExtTest.Probability.CramerDistanceEmpirical

/-- The Bernoulli law on the real line with parameter `q`, for `q ∈ [0, 1]` (and `δ_0` outside). -/
noncomputable def bern (q : ℝ) : ProbabilityMeasure ℝ :=
  if hq : q ∈ Icc (0 : ℝ) 1 then
    ⟨ENNReal.ofReal (1 - q) • Measure.dirac 0 + ENNReal.ofReal q • Measure.dirac 1, ⟨by
      simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by linarith [hq.2]) hq.1]
      simp⟩⟩
  else ⟨Measure.dirac 0, inferInstance⟩

theorem bern_spec : ∀ q ∈ Icc (0 : ℝ) 1, (bern q : Measure ℝ) =
    ENNReal.ofReal (1 - q) • Measure.dirac 0 + ENNReal.ofReal q • Measure.dirac 1 := by
  intro q hq
  simp [bern, hq]

/-! ### The extra term -/

-- For a point mass the extra term vanishes.
example (a : ℝ) :
    ∫⁻ t, ENNReal.ofReal (cdf (Measure.dirac a) t * (1 - cdf (Measure.dirac a) t)) = 0 := by
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases h : a ≤ t <;>
    simp [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic, h]

-- The distribution function of the Bernoulli law with parameter `1/2`.
theorem cdf_bern_half (t : ℝ) : cdf (bern (1 / 2) : Measure ℝ) t =
    if t < 0 then 0 else if t < 1 then 1 / 2 else 1 := by
  have hh : ENNReal.ofReal (1 - 1 / 2) = ENNReal.ofReal (1 / 2) := by norm_num
  rw [cdf_eq_real, measureReal_def, bern_spec _ ⟨by norm_num, by norm_num⟩, add_apply,
    smul_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Iic,
    Measure.dirac_apply' _ measurableSet_Iic, hh, smul_eq_mul, smul_eq_mul]
  rcases lt_or_ge t 0 with h0 | h0
  · rw [indicator_of_notMem (show (0 : ℝ) ∉ Iic t from not_le.2 h0),
      indicator_of_notMem (show (1 : ℝ) ∉ Iic t from fun h ↦ by linarith [mem_Iic.1 h])]
    simp [h0]
  · rw [indicator_of_mem (show (0 : ℝ) ∈ Iic t from h0)]
    rcases lt_or_ge t 1 with h1 | h1
    · rw [indicator_of_notMem (show (1 : ℝ) ∉ Iic t from not_le.2 h1)]
      simp only [not_lt.2 h0, h1, ↓reduceIte, Pi.one_apply, mul_one, mul_zero, add_zero]
      rw [ENNReal.toReal_ofReal (by norm_num)]
    · rw [indicator_of_mem (show (1 : ℝ) ∈ Iic t from h1)]
      simp only [not_lt.2 h0, not_lt.2 h1, ↓reduceIte, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
      norm_num

-- For the Bernoulli law with parameter `1/2` the extra term is `1/4`.
theorem extra_bern_half :
    ∫⁻ t, ENNReal.ofReal (cdf (bern (1 / 2) : Measure ℝ) t *
      (1 - cdf (bern (1 / 2) : Measure ℝ) t)) = ENNReal.ofReal (1 / 4) := by
  have h : ∀ t, ENNReal.ofReal (cdf (bern (1 / 2) : Measure ℝ) t *
      (1 - cdf (bern (1 / 2) : Measure ℝ) t)) =
        (Ico 0 1).indicator (fun _ ↦ ENNReal.ofReal (1 / 4)) t := by
    intro t
    rw [cdf_bern_half]
    by_cases h0 : t < 0
    · rw [indicator_of_notMem (show t ∉ Ico (0 : ℝ) 1 from fun h ↦ absurd h.1 (not_le.2 h0))]
      simp [h0]
    · by_cases h1 : t < 1
      · rw [indicator_of_mem (show t ∈ Ico (0 : ℝ) 1 from ⟨le_of_not_gt h0, h1⟩)]
        simp only [h0, h1, ↓reduceIte]
        congr 1
        norm_num
      · rw [indicator_of_notMem (show t ∉ Ico (0 : ℝ) 1 from fun h ↦ h1 h.2)]
        simp [h0, h1]
  simp_rw [h]
  rw [lintegral_indicator_const measurableSet_Ico, Real.volume_Ico]
  norm_num

-- With one sample of the Bernoulli law with parameter `1/2`, the expected squared Cramér distance
-- to any law `Q` equals the squared Cramér distance from the law to `Q` plus `1/4`, in `[0, ∞]`.
example (Q : ProbabilityMeasure ℝ) :
    ∫⁻ x, cramerDistance ⟨Measure.dirac x, inferInstance⟩ Q ^ 2 ∂(bern (1 / 2) : Measure ℝ) =
      cramerDistance (bern (1 / 2)) Q ^ 2 + ENNReal.ofReal (1 / 4) := by
  have h := (lintegral_cramerDistance_empirical_sq (μ := (bern (1 / 2) : Measure ℝ))
    (m := 1) one_pos (X := fun _ ↦ id) (fun _ ↦ measurable_id)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) (P := bern (1 / 2))
    (fun _ ↦ Measure.map_id) (Phat := fun x ↦ ⟨Measure.dirac x, inferInstance⟩)
    (fun x ↦ by simp)).1 Q
  rw [h, extra_bern_half]
  simp

/-! ### The Bernoulli counterexample for the 1-Wasserstein distance at `p = 1/4` -/

private theorem quarter_mem : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

-- The expected distance to one sample is `1/4` at `q = 0` and `3/8` at `q = 1/4`.
example :
    ∫⁻ x, wasserstein 1 ⟨Measure.dirac x, inferInstance⟩ (bern 0)
        ∂(bern (1 / 4) : Measure ℝ) = ENNReal.ofReal (1 / 4) ∧
      ∫⁻ x, wasserstein 1 ⟨Measure.dirac x, inferInstance⟩ (bern (1 / 4))
        ∂(bern (1 / 4) : Measure ℝ) = ENNReal.ofReal (3 / 8) := by
  have h := (wasserstein_one_bernoulli_sample bern_spec quarter_mem).2.1
  refine ⟨(h 0 ⟨le_rfl, zero_le_one⟩).trans ?_, (h _ quarter_mem).trans ?_⟩ <;> norm_num

-- The expected distance to one sample prefers `q = 0` to `q = 1/4`, while the distance to `P`
-- vanishes at `q = 1/4`.
example :
    ∫⁻ x, wasserstein 1 ⟨Measure.dirac x, inferInstance⟩ (bern 0)
        ∂(bern (1 / 4) : Measure ℝ) <
      ∫⁻ x, wasserstein 1 ⟨Measure.dirac x, inferInstance⟩ (bern (1 / 4))
        ∂(bern (1 / 4) : Measure ℝ) ∧
    wasserstein 1 (bern (1 / 4)) (bern (1 / 4)) = 0 := by
  obtain ⟨h1, -, h3, -⟩ := wasserstein_one_bernoulli_sample bern_spec quarter_mem
  exact ⟨h3 (by norm_num) _ quarter_mem (by norm_num), ((h1 _ quarter_mem).2).2 rfl⟩

end MathlibExtTest.Probability.CramerDistanceEmpirical
