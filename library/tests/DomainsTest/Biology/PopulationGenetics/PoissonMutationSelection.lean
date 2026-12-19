/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.PoissonMutationSelection

/-! # Tests for Poisson mutation–selection equilibrium

Corollaries of `poisson_mutation_selection_equilibrium` on the non-degenerate
instance `U = 1`, `s = 1 / 2`, `μ = Po(2)`: integrability of fitness, positivity
and value of mean fitness, the selection law being a probability measure, the
generation fixed point, its pushforward, and the mutation-free frequency.
-/

@[expose] public section

namespace DomainsTest.Biology.PoissonMutationSelection

open WantedExt.Biology.PoissonMutationSelectionWanted
open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.PoissonWeakConvergence
open scoped NNReal ENNReal

private lemma hpoisson_test : Measure.map (Nat.cast : ℕ → ℝ)
    (poissonMeasure (Real.toNNReal 2)) =
    (poissonProbMeasure (Real.toNNReal ((1 : ℝ) / (1 / 2))) : Measure ℝ) := by
  have h2 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
  have hrfl : Measure.map (Nat.cast : ℕ → ℝ) (poissonMeasure (Real.toNNReal 2)) =
      (poissonProbMeasure (Real.toNNReal 2) : Measure ℝ) := rfl
  rw [h2]
  exact hrfl

theorem test_integrable :
    Integrable (fitness ((1 : ℝ) / 2)) (poissonMeasure (Real.toNNReal 2)) := by
  have h := poisson_mutation_selection_equilibrium (1 : ℝ) ((1 : ℝ) / 2) (by norm_num)
    (by norm_num) (by norm_num) (poissonMeasure (Real.toNNReal 2)) hpoisson_test
  exact h.1

theorem test_mean_pos :
    0 < ∫ k, fitness ((1 : ℝ) / 2) k ∂(poissonMeasure (Real.toNNReal 2)) := by
  have h := poisson_mutation_selection_equilibrium (1 : ℝ) ((1 : ℝ) / 2) (by norm_num)
    (by norm_num) (by norm_num) (poissonMeasure (Real.toNNReal 2)) hpoisson_test
  exact h.2.1

theorem test_select_probability :
    IsProbabilityMeasure (select ((1 : ℝ) / 2) (poissonMeasure (Real.toNNReal 2))) := by
  have h := poisson_mutation_selection_equilibrium (1 : ℝ) ((1 : ℝ) / 2) (by norm_num)
    (by norm_num) (by norm_num) (poissonMeasure (Real.toNNReal 2)) hpoisson_test
  exact h.2.2.1

theorem test_generation_fixed : generation (1 : ℝ) ((1 : ℝ) / 2)
    (poissonMeasure (Real.toNNReal 2)) = poissonMeasure (Real.toNNReal 2) := by
  have h := poisson_mutation_selection_equilibrium (1 : ℝ) ((1 : ℝ) / 2) (by norm_num)
    (by norm_num) (by norm_num) (poissonMeasure (Real.toNNReal 2)) hpoisson_test
  exact h.2.2.2.1

theorem test_generation_pushforward : Measure.map (Nat.cast : ℕ → ℝ) (generation (1 : ℝ)
    ((1 : ℝ) / 2) (poissonMeasure (Real.toNNReal 2))) =
    (poissonProbMeasure (Real.toNNReal ((1 : ℝ) / (1 / 2))) : Measure ℝ) := by
  have h := poisson_mutation_selection_equilibrium (1 : ℝ) ((1 : ℝ) / 2) (by norm_num)
    (by norm_num) (by norm_num) (poissonMeasure (Real.toNNReal 2)) hpoisson_test
  exact h.2.2.2.2.1

theorem test_mean_fitness : (∫ k, fitness ((1 : ℝ) / 2) k ∂(poissonMeasure (Real.toNNReal 2))) =
    Real.exp (-1) := by
  have h := poisson_mutation_selection_equilibrium (1 : ℝ) ((1 : ℝ) / 2) (by norm_num)
    (by norm_num) (by norm_num) (poissonMeasure (Real.toNNReal 2)) hpoisson_test
  exact h.2.2.2.2.2.1

theorem test_zero_class : (poissonMeasure (Real.toNNReal 2)).real {0} = Real.exp (-2) := by
  have h := poisson_mutation_selection_equilibrium (1 : ℝ) ((1 : ℝ) / 2) (by norm_num)
    (by norm_num) (by norm_num) (poissonMeasure (Real.toNNReal 2)) hpoisson_test
  have h7 := h.2.2.2.2.2.2
  have h2 : (1 : ℝ) / ((1 : ℝ) / 2) = 2 := by norm_num
  rw [h2] at h7
  exact h7

end DomainsTest.Biology.PoissonMutationSelection
