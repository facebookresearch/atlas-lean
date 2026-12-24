/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.SFSModelLikelihood
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Tests for the simulation-based likelihood under a genealogy law -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
open Domains.Biology.PopulationGenetics.Coalescent.SFSCompositeLikelihood
open MathlibExt.Biology.PopulationGenetics.Coalescent.SiteFrequencySpectrum

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.SFSModelLikelihood

-- The model puts equal weight on two genealogies of lengths one and two.
private def lengths : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![1, 1]]

private lemma exp_log_two_mul_two : Real.exp (Real.log 2 * 2) = 4 := by
  rw [mul_two, Real.exp_add]
  norm_num [Real.exp_log]

example : expectedFraction (uniformOn Set.univ) lengths 0 = 2 / 3 := by
  rw [(empirical_estimators lengths 0).1]
  norm_num [pooledFraction, treeLength, lengths, Fin.sum_univ_succ]

-- Only the second genealogy is simulated. The class fractions are both 1/2, but the
-- monomorphic weight is the model average 3/8, not the simulation estimate 1/4.
example : simulationBasedCompositeLikelihood (uniformOn Set.univ) lengths (Real.log 2)
    (fun _ : Fin 1 => 1) 4 ![2, 1] = 375 / 32768 := by
  have h := exp_log_two_mul_two
  rw [simulationBasedCompositeLikelihood_eq _ _ _ _ _ 3 _ (by decide),
    (empirical_estimators lengths (Real.log 2)).2]
  norm_num [meanNoMutation, Fintype.expect_eq_sum_div_card, pooledFraction, treeLength,
    lengths, Fin.sum_univ_succ, Fin.prod_univ_two, Real.exp_neg, Real.exp_log, h]

-- A joint spectrum with no observed sites has score one even at zero pooled length.
example {a b : ℕ} (μ : ℝ) : simulationBasedCompositeLikelihood (Measure.dirac ())
    (fun _ (_ : Fin a × Fin b) => 0) μ (fun _ : Fin 1 => ()) 0 (fun _ => 0) = 1 := by
  rw [simulationBasedCompositeLikelihood_eq _ _ _ _ _ 0 _ (by simp)]
  simp

-- Two samples of one copy each: the joint spectrum has just the two off-diagonal cells.
example :
    let J := {p : Fin 2 × Fin 2 // p.1 ≠ p.2}
    simulationBasedCompositeLikelihood (uniformOn Set.univ) (fun (_ : Fin 1) (_ : J) => 1)
      (Real.log 2) id 3 (fun _ => 1) = 9 / 256 := by
  intro J
  have hJ : Fintype.card J = 2 := by decide
  have h := exp_log_two_mul_two
  rw [simulationBasedCompositeLikelihood_eq _ _ _ _ _ 2 _ (by simp [hJ]),
    (empirical_estimators _ _).2]
  norm_num [meanNoMutation, Fintype.expect_eq_sum_div_card, pooledFraction, treeLength,
    Real.exp_neg, h, hJ]

-- A zero-length simulation alongside a positive-length one is allowed.
example : (∑ i, pooledFraction (fun r (j : ↥(Ico 1 2)) =>
    sfsLength 2 j [[1, 1]] (fun _ => (![0, 1] : Fin 2 → ℝ) r)) i) = 1 := by
  apply sum_pooledFraction_sfsLength (n := 2) (fun _ : Fin 2 => [[1, 1]])
    (fun r _ => (![0, 1] : Fin 2 → ℝ) r)
  · simp
  · simp
  · simp
  · norm_num [Fin.sum_univ_succ]

-- With no branch length the mutation count vector is almost surely zero.
example (μ : ℝ≥0) :
    (siteCountLaw (uniformOn Set.univ) (fun (_ : Fin 1) (_ : Fin 2) => 0)
      measurable_const μ).real {0} = 1 := by
  rw [siteCountLaw_zero, (empirical_estimators _ _).2]
  simp [meanNoMutation, treeLength]

end DomainsTest.Biology.PopulationGenetics.Coalescent.SFSModelLikelihood
