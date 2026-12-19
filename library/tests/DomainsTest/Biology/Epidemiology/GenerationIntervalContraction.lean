/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.GenerationIntervalContraction

/-!
# Tests for generation interval contraction

A two-point contact law contracts strictly when only early contacts transmit.
A constant contact law attains equality with competition, and a two-point law
attains equality without competition.
-/

open MeasureTheory ProbabilityTheory
open MeasureTheory.Measure
open WantedExt.Biology.GenerationIntervalContractionWanted
open scoped ENNReal

namespace DomainsTest.Biology.Epidemiology.GenerationIntervalContraction

private noncomputable def population : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 3

private instance : IsProbabilityMeasure population := by
  constructor
  norm_num [population, add_apply, smul_apply, ENNReal.inv_two_add_inv_two]

private noncomputable def contact (ω : ℝ) : ℝ≥0∞ := if ω = 1 then 1 else 3

private noncomputable def escape (x : ℝ) : ℝ := if x ≤ 1 then 1 else 0

private lemma contact_measurable : Measurable contact :=
  Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const

private lemma contact_positive (ω : ℝ) : 0 < contact ω := by
  dsimp [contact]
  split_ifs <;> norm_num

private lemma contact_finite : {ω | contact ω < ∞} = Set.univ := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  dsimp [contact]
  split_ifs <;> norm_num

private lemma escape_measurable : Measurable escape :=
  measurable_const.indicator measurableSet_Iic

private lemma escape_range (x : ℝ) : 0 ≤ escape x ∧ escape x ≤ 1 := by
  dsimp [escape]
  split_ifs <;> norm_num

private lemma escape_antitone : AntitoneOn escape (Set.Ioi 0) := by
  intro x _ y _ hxy
  dsimp [escape]
  split_ifs <;> norm_num; linarith

private lemma population_restrict : population.restrict {1} =
    (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := by
  simp [population]

private lemma population_one : population {1} = (1 / 2 : ℝ≥0∞) := by
  simp [population, add_apply, smul_apply]

private lemma population_cond : population[|{1}] = Measure.dirac 1 := by
  rw [ProbabilityTheory.cond, population_restrict, population_one, smul_smul,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_smul]

private lemma selected_early :
    Measure.map (fun ω => (contact ω).toReal) (population.restrict {1}) =
      (Measure.map (fun ω => (contact ω).toReal)
        (population.restrict {ω | contact ω < ∞})).withDensity
          (fun x => ENNReal.ofReal (escape x)) := by
  have hX := contact_measurable.ennreal_toReal
  rw [contact_finite, Measure.restrict_univ, population_restrict, population,
    Measure.map_add _ _ hX,
    Measure.map_smul (μ := Measure.dirac 1) _ hX.aemeasurable,
    Measure.map_smul (μ := Measure.dirac 3) _ hX.aemeasurable,
    Measure.map_dirac' hX 1, Measure.map_dirac' hX 3]
  norm_num [contact, escape, withDensity_add_measure, withDensity_smul_measure,
    dirac_withDensity]

private lemma contact_integrable (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (fun ω => (contact ω).toReal) ν := by
  apply Integrable.of_bound contact_measurable.ennreal_toReal.aestronglyMeasurable 3
  exact Filter.Eventually.of_forall fun ω => by
    dsimp [contact]
    split_ifs <;> norm_num

example :
    (∫ ω, (contact ω).toReal ∂population[|{1}]) ≤
      ∫ ω, (contact ω).toReal ∂population ∧
    (∫ ω, (contact ω).toReal ∂population[|{1}]) <
      ∫ ω, (contact ω).toReal ∂population := by
  have h := mean_generationInterval_le_mean_contactInterval population contact
      (fun ω => (contact ω).toReal) {1} escape contact_measurable
      (Filter.Eventually.of_forall contact_positive) (measurableSet_singleton 1)
      (by rw [contact_finite]; exact Set.subset_univ _)
      (by rw [contact_finite]; simp)
      (by norm_num [population, add_apply, smul_apply])
      (Filter.Eventually.of_forall fun _ => rfl) escape_measurable escape_range
      escape_antitone selected_early (contact_integrable _) (contact_integrable _)
  have hmean : (∫ ω, (contact ω).toReal ∂population) = 2 := by
    rw [population, integral_add_measure
      ((contact_integrable (Measure.dirac 1)).smul_measure (by simp))
      ((contact_integrable (Measure.dirac 3)).smul_measure (by simp))]
    norm_num [integral_smul_measure, contact]
  have hearly : (∫ ω, (contact ω).toReal ∂population[|{1}]) = 1 := by
    rw [population_cond]
    norm_num [contact]
  constructor
  · simpa only [contact_finite, cond_univ] using h.1
  · rw [hmean, hearly]
    norm_num

example : (∫ _ : ℝ, (2 : ℝ) ∂population[|{1}]) =
    ∫ _ : ℝ, (2 : ℝ) ∂population := by
  have hselection :
      Measure.map (fun _ : ℝ => (2 : ℝ≥0∞).toReal) (population.restrict {1}) =
        (Measure.map (fun _ : ℝ => (2 : ℝ≥0∞).toReal)
          (population.restrict {ω : ℝ | (2 : ℝ≥0∞) < ∞})).withDensity
            (fun _ => ENNReal.ofReal (1 / 2 : ℝ)) := by
    have hfinite : {ω : ℝ | (2 : ℝ≥0∞) < ∞} = Set.univ := by ext; norm_num
    rw [hfinite, Measure.restrict_univ, Measure.map_const, Measure.map_const]
    norm_num [Measure.restrict_apply, population_one, dirac_withDensity,
      ENNReal.ofReal_div_of_pos]
  have h := mean_generationInterval_le_mean_contactInterval population (fun _ => 2) (fun _ => 2)
      {1} (fun _ => 1 / 2) measurable_const (by norm_num)
      (measurableSet_singleton 1) (by intro ω _; norm_num)
      (by norm_num) (by norm_num [population, add_apply, smul_apply])
      (by norm_num) measurable_const (by intro x; norm_num) (antitone_const.antitoneOn _)
      hselection (by simp) (integrable_const _)
  simpa using h.2.1 ⟨2, by norm_num⟩

example : (∫ ω : ℝ, ω ∂population) =
    ∫ ω, (contact ω).toReal ∂population := by
  have hGi : Integrable (fun ω : ℝ => ω) population := by
    apply Integrable.of_bound measurable_id.aestronglyMeasurable 3
    norm_num [population]
  have h := mean_generationInterval_le_mean_contactInterval population contact
      (fun ω => ω) Set.univ (fun _ => 1) contact_measurable
      (Filter.Eventually.of_forall contact_positive) MeasurableSet.univ
      (by rw [contact_finite]) (by rw [contact_finite]; simp) (by simp)
      (by norm_num [population, contact]) measurable_const
      (by intro x; norm_num) (antitone_const.antitoneOn _)
      (by simp [contact_finite]) (contact_integrable _) (by simpa only [cond_univ] using hGi)
  have heq := h.2.2 (Filter.Eventually.of_forall fun _ => rfl)
  simpa only [contact_finite, cond_univ] using heq

end DomainsTest.Biology.Epidemiology.GenerationIntervalContraction
