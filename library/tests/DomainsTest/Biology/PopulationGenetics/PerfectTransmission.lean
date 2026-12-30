/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.PerfectTransmission

/-!
# A two-haplotype equilibrium with nonzero selection potential

The resident allele transmits uniformly. The other allele is absent and transmits
perfectly. One of the three viabilities is zero.
-/

open WantedExt.Biology.NeutralTransmissionModifierWanted
open MathlibExt.Biology.PopulationGenetics.Selection
open scoped ENNReal

noncomputable section

private def rule (a i j b _k : Bool) : ℝ :=
  if a || b then (if i = j then 1 else 0) else 1 / 2

private def model : NeutralModifierModel Bool Bool where
  biparentalTransmission _ _ _ := 1 / 2
  biparental_nonneg _ _ _ := by norm_num
  biparental_sum _ _ := by norm_num [Fintype.sum_bool]
  biparental_symm _ _ _ := rfl
  viability j k := (if j then 1 else 0) + (if k then 1 else 0)
  viability_nonneg i j := by cases i <;> cases j <;> norm_num
  viability_symm _ _ := add_comm _ _
  recombination := 1 / 2
  recombination_nonneg := by norm_num
  recombination_le_one := by norm_num
  transmission := rule
  recombinedTransmission := rule
  transmission_nonneg _ _ _ _ _ := by unfold rule; split_ifs <;> norm_num
  recombined_nonneg _ _ _ _ _ := by unfold rule; split_ifs <;> norm_num
  transmission_sum a j b _ := by cases j <;> unfold rule <;> split <;> norm_num [Fintype.sum_bool]
  recombined_sum a j b _ := by cases j <;> unfold rule <;> split <;> norm_num [Fintype.sum_bool]
  transmission_phase _ _ _ _ _ := by simp only [rule, Bool.or_comm]
  recombined_phase _ _ _ _ _ := by simp only [rule, Bool.or_comm]

private def equilibrium : ModifierEquilibrium model where
  frequencies a _ := if a then 0 else 1 / 2
  frequencies_nonneg a _ := by cases a <;> norm_num
  frequencies_sum := by norm_num [Fintype.sum_bool]
  equilibrium a i := by
    cases a <;> norm_num [nextGeneration, modifierMeanFitness, diploidMeanFitness, model,
      rule, selectedFrequencies, Fintype.sum_bool]
  marginal_pos i := by
    cases i <;> norm_num [modifierMarginalFitness, marginalFitness, selectedFrequencies,
      Fintype.sum_bool, model]
  mean_pos := by
    norm_num [modifierMeanFitness, diploidMeanFitness, selectedFrequencies, Fintype.sum_bool, model]

-- The marginal fitnesses are 1/2 and 3/2, with mean 1 and variance 1/4.
example :
    let a := (externalLocalStability model equilibrium true).val
    1 < a.radius ∧ ENNReal.ofReal (5 / 4) ≤ a.radius ∧ a.radius ≤ ENNReal.ofReal (3 / 2) ∧
      (1 / 4 : ℝ) ≤ a.selectionPotential := by
  let f := modifierMarginalFitness model equilibrium.frequencies
  let v := selectedFrequencies equilibrium.frequencies
  let b := modifierMeanFitness model equilibrium.frequencies
  have hvar : (b ^ 2)⁻¹ * (∑ i, v i * (f i ^ 2 - b ^ 2)) = 1 / 4 := by
    norm_num [f, v, b, modifierMeanFitness, modifierMarginalFitness, marginalFitness,
      diploidMeanFitness, selectedFrequencies, model, equilibrium, Fintype.sum_bool]
  intro a
  have hmax : a.selectionPotential = 1 / 2 := by
    rw [show a.selectionPotential = Finset.univ.sup' Finset.univ_nonempty f / b - 1 from rfl]
    have hu : (Finset.univ : Finset Bool) = {false, true} := by decide
    simp [hu, f, b, modifierMarginalFitness, marginalFitness, modifierMeanFitness,
      diploidMeanFitness, selectedFrequencies, model, equilibrium]
    norm_num
  obtain ⟨_, hid, hs, ⟨hz, _⟩, hl, ha, hv⟩ := perfectTransmission_bounds model equilibrium true
    (by intro i; norm_num [selectedFrequencies, equilibrium, Fintype.sum_bool])
    (by intros; simp [model, rule]) (by intros; simp [model, rule])
  have hr : model.recombination ∈ Set.Icc (0 : ℝ) (1 / 2) := by norm_num [model]
  rw [show a.radius = _ from hid]
  refine ⟨hs (by rw [hmax]; norm_num) _ hr, ?_, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (hl _ hr)
    rw [hvar]
    norm_num
  · refine le_trans (ha (by constructor <;> norm_num) hr hr.1) (le_of_eq ?_)
    rw [hz, hmax]
    norm_num
  · rw [← hvar]
    exact hv

end
