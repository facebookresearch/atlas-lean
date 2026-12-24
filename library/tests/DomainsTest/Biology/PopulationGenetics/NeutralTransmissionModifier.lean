/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.NeutralTransmissionModifier

/-! # Checks for the external local stability of a neutral transmission modifier

The three fields of `externalLocalStability` are the expressions of its specification. Perfect
biparental transmission sums to one over the offspring haplotype. A one-haplotype, one-allele
model with viability `1` has an equilibrium, so the structure is satisfiable; there the matrix is
the identity and the selection potential is zero. -/

namespace DomainsTest.Biology.PopulationGenetics.NeutralTransmissionModifier

open MathlibExt.Biology.PopulationGenetics.Selection
open WantedExt.Biology.NeutralTransmissionModifierWanted

variable {ι μ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype μ] [Nonempty μ]

-- The three fields hold by definition.
example (model : NeutralModifierModel ι μ) (eq : ModifierEquilibrium model) (b : μ) :
    (externalLocalStability model eq b).1.matrix = omega model eq b * fitnessDiagonal model eq :=
  rfl

example (model : NeutralModifierModel ι μ) (eq : ModifierEquilibrium model) (b : μ) :
    (externalLocalStability model eq b).1.radius =
      spectralRadius ℂ ((omega model eq b * fitnessDiagonal model eq).map (algebraMap ℝ ℂ)) :=
  rfl

example (model : NeutralModifierModel ι μ) (eq : ModifierEquilibrium model) (b : μ) :
    (externalLocalStability model eq b).1.selectionPotential =
      Finset.univ.sup' Finset.univ_nonempty (modifierMarginalFitness model eq.frequencies) /
        modifierMeanFitness model eq.frequencies - 1 :=
  (externalLocalStability model eq b).2.2.2

-- Perfect biparental transmission sums to one over the offspring haplotype.
example (j k : ι) : ∑ i, perfectTransmission i j k = 1 := by
  simp only [perfectTransmission, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  norm_num

-- A model with one selected haplotype and one modifier allele.
private noncomputable def unitModel : NeutralModifierModel Unit Unit where
  biparentalTransmission _ _ _ := 1
  biparental_nonneg _ _ _ := zero_le_one
  biparental_sum _ _ := by simp
  biparental_symm _ _ _ := rfl
  viability _ _ := 1
  viability_nonneg _ _ := zero_le_one
  viability_symm _ _ := rfl
  recombination := 0
  recombination_nonneg := le_rfl
  recombination_le_one := zero_le_one
  transmission _ _ _ _ _ := 1
  recombinedTransmission _ _ _ _ _ := 1
  transmission_nonneg _ _ _ _ _ := zero_le_one
  recombined_nonneg _ _ _ _ _ := zero_le_one
  transmission_sum _ _ _ _ := by simp
  recombined_sum _ _ _ _ := by simp
  transmission_phase _ _ _ _ _ := rfl
  recombined_phase _ _ _ _ _ := rfl

-- Its unique frequency vector is an equilibrium with positive fitnesses.
private noncomputable def unitEquilibrium : ModifierEquilibrium unitModel where
  frequencies _ _ := 1
  frequencies_nonneg _ _ := zero_le_one
  frequencies_sum := by simp
  equilibrium _ _ := by
    simp [nextGeneration, modifierMeanFitness, diploidMeanFitness, selectedFrequencies, unitModel]
  marginal_pos _ := by
    simp [modifierMarginalFitness, marginalFitness, selectedFrequencies, unitModel]
  mean_pos := by
    simp [modifierMeanFitness, diploidMeanFitness, selectedFrequencies, unitModel]

-- There the stability matrix is the identity.
example : (externalLocalStability unitModel unitEquilibrium ()).1.matrix = 1 := by
  ext i j
  simp [externalLocalStability, omega, fitnessDiagonal, modifierMarginalFitness, marginalFitness,
    modifierMeanFitness, diploidMeanFitness, selectedFrequencies, unitModel, unitEquilibrium]

-- And the selection potential is zero.
example : (externalLocalStability unitModel unitEquilibrium ()).1.selectionPotential = 0 := by
  simp [externalLocalStability, modifierMarginalFitness, marginalFitness, modifierMeanFitness,
    diploidMeanFitness, selectedFrequencies, unitModel, unitEquilibrium]

end DomainsTest.Biology.PopulationGenetics.NeutralTransmissionModifier
