/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.Coalescent.InverseInstantaneousCoalescenceRate
import Mathlib.Tactic.NormNum

/-!
# Tests for inverse instantaneous coalescence rate

The uniform law on `(1, 2)` exercises a finite endpoint, positive interior survival,
infinite IICR before the support, undefined IICR at and beyond the endpoint, and a density
changed at one interior point. These test the IICR and hazard characterization in the
imported module.

Sources: S. Boitard, A. Arredondo, L. Chikhi and O. Mazet, "Heterogeneity in effective size
across the genome: effects on the inverse instantaneous coalescence rate (IICR) and
implications for demographic inference under linked selection", Genetics (2022), definition
and Equation 2, https://doi.org/10.1093/genetics/iyac008; O. Mazet, W. Rodríguez, S. Grusea,
S. Boitard and L. Chikhi, "On the importance of being structured: instantaneous coalescence
rates and human evolution--lessons for ancestral population size inference?", Heredity 116
(2016), 362–371, Equations 5 and 9, https://doi.org/10.1038/hdy.2015.104.
-/

namespace DomainsTest.Biology.InverseInstantaneousCoalescenceRate

open MeasureTheory Set
open scoped ENNReal
open WantedExt.Biology.InverseInstantaneousCoalescenceRateWanted
open MathlibExt.Probability.Statistics.CountingProcess.ContinuousTime

private noncomputable def law : Measure ℝ := volume.restrict (Ioo 1 2)

private noncomputable def density : ℝ → ℝ≥0∞ := (Ioo 1 2).indicator 1

private lemma measurable_density : Measurable density :=
  measurable_const.indicator measurableSet_Ioo

private instance : IsProbabilityMeasure law := by
  constructor
  norm_num [law, Measure.restrict_apply, Real.volume_Ioo]

private lemma density_law : volume.withDensity density = law := by
  rw [density, withDensity_indicator measurableSet_Ioo, withDensity_one]
  rfl

private lemma nonnegative_law : law (Iio 0) = 0 := by
  have h : Iio (0 : ℝ) ∩ Ioo 1 2 = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
    intro hx hx1 _
    exact (not_lt_of_ge (le_trans (by norm_num : (0 : ℝ) ≤ 1) hx1.le)) hx
  simp [law, Measure.restrict_apply, h]

private lemma survival_before (t : ℝ) (ht : t ≤ 1) : survival law t = 1 := by
  have h : Ioi t ∩ Ioo (1 : ℝ) 2 = Ioo 1 2 :=
    inter_eq_right.2 fun _ hx => lt_of_le_of_lt ht hx.1
  norm_num [survival, law, Measure.restrict_apply, h, Real.volume_Ioo]

private lemma survival_inside (t : ℝ) (ht : 1 ≤ t) :
    survival law t = ENNReal.ofReal (2 - t) := by
  have h : Ioi t ∩ Ioo (1 : ℝ) 2 = Ioo t 2 := by
    ext x
    constructor
    · exact fun hx => ⟨hx.1, hx.2.2⟩
    · exact fun hx => ⟨hx.1, lt_of_le_of_lt ht hx.1, hx.2⟩
  norm_num [survival, law, Measure.restrict_apply, h, Real.volume_Ioo]

private lemma survival_after (t : ℝ) (ht : 2 ≤ t) : survival law t = 0 := by
  rw [survival_inside t (le_trans (by norm_num) ht)]
  exact ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 ht)

example : law (Ici (3 / 2)) = survival law (3 / 2) :=
  (iicr_eq_reciprocal_hazard law density measurable_density nonnegative_law density_law).1 _

example : hazardMeasure law = volume.withDensity (fun t => density t / survival law t) :=
  (iicr_eq_reciprocal_hazard law density measurable_density nonnegative_law density_law).2.1

example (t : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal t < survivalEndpoint law ↔ t < 2 := by
  rw [(iicr_eq_reciprocal_hazard law density measurable_density nonnegative_law
    density_law).2.2.1 t ht]
  by_cases h : t ≤ 1
  · rw [survival_before t h]
    exact iff_of_true (by norm_num) (lt_of_le_of_lt h (by norm_num))
  · rw [survival_inside t (le_of_lt (lt_of_not_ge h)), ENNReal.ofReal_pos]
    exact sub_pos

example : iicr law density (3 / 2) = some (1 / 2) ∧
    iicr law density (3 / 2) = some ((density (3 / 2) / survival law (3 / 2))⁻¹) := by
  have hpos : 0 < survival law (3 / 2) := by
    rw [survival_inside (3 / 2) (by norm_num)]
    norm_num
  have hend := (iicr_eq_reciprocal_hazard law density measurable_density nonnegative_law
    density_law).2.2.1 (3 / 2) (by norm_num)
  have h := (iicr_eq_reciprocal_hazard law density measurable_density nonnegative_law
    density_law).2.2.2.1 (3 / 2) (by norm_num) (hend.2 hpos)
  refine ⟨?_, h.2⟩
  convert h.1 using 1
  norm_num [survival_inside (3 / 2) (by norm_num), density, indicator, ENNReal.ofReal_div_of_pos]

example (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) : iicr law density t = some ∞ := by
  apply (iicr_eq_reciprocal_hazard law density measurable_density nonnegative_law
    density_law).2.2.2.2.1 t ht
  · rw [survival_before t ht1]
    norm_num
  · simp [density, indicator, not_lt_of_ge ht1]

example (t : ℝ) (ht : 2 ≤ t) : iicr law density t = none := by
  apply ((iicr_eq_reciprocal_hazard law density measurable_density nonnegative_law
    density_law).2.2.2.2.2.1 t (le_trans (by norm_num) ht)).2
  exact survival_after t ht

example : iicr law density (-1) = none := by
  simp [iicr]

open scoped Classical in
private noncomputable def changedDensity (t : ℝ) : ℝ≥0∞ :=
  if t = 3 / 2 then 0 else density t

private lemma measurable_changedDensity : Measurable changedDensity :=
  Measurable.ite (measurableSet_singleton (3 / 2)) measurable_const measurable_density

private lemma changedDensity_ae : changedDensity =ᵐ[volume] density := by
  have h : ∀ᵐ t : ℝ ∂volume, t ≠ 3 / 2 := by
    simpa only [ae_iff, not_not, ofPred_eq_eq_singleton] using
      (measure_singleton (μ := (volume : Measure ℝ)) (3 / 2 : ℝ))
  filter_upwards [h] with t ht
  simp [changedDensity, ht]

private lemma changedDensity_law : volume.withDensity changedDensity = law :=
  (withDensity_congr_ae changedDensity_ae).trans density_law

example : iicr law density =ᵐ[volume] iicr law changedDensity :=
  (iicr_eq_reciprocal_hazard law density measurable_density nonnegative_law
    density_law).2.2.2.2.2.2 changedDensity measurable_changedDensity changedDensity_law

example : iicr law changedDensity (3 / 2) = some ∞ := by
  apply (iicr_eq_reciprocal_hazard law changedDensity measurable_changedDensity
    nonnegative_law changedDensity_law).2.2.2.2.1 (3 / 2) (by norm_num)
  · rw [survival_inside (3 / 2) (by norm_num)]
    norm_num
  · simp [changedDensity]

end DomainsTest.Biology.InverseInstantaneousCoalescenceRate
