/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.SFSCompositeLikelihood
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Boundary and regression tests for the simulation-based SFS likelihood -/

noncomputable section

open Finset Domains.Biology.PopulationGenetics.Coalescent.SFSCompositeLikelihood
open scoped BigOperators

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.SFSCompositeLikelihood

-- Two three-leaf trees, with (three-lineage, two-lineage) holding times (1/6, 1/4)
-- and (1/3, 1). Columns are the singleton and doubleton branch lengths.
private def trees : Fin 2 → Fin 2 → ℝ := ![![3 / 4, 1 / 4], ![2, 1]]

private theorem pooledSingleton : pooledFraction trees 0 = 11 / 16 := by
  change (∑ k : Fin 2, trees k 0) / (∑ k : Fin 2, treeLength (trees k)) = 11 / 16
  norm_num [treeLength, trees, Fin.sum_univ_two]

example : (𝔼 k, trees k 0 / treeLength (trees k)) = 17 / 24 ∧
    pooledFraction trees 0 ≠ (𝔼 k, trees k 0 / treeLength (trees k)) := by
  rw [pooledSingleton]
  norm_num [treeLength, trees, Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]

private theorem exp_three_log_two : Real.exp (Real.log 2 * 3) = 8 := by
  rw [show Real.log 2 * 3 = Real.log 2 + Real.log 2 + Real.log 2 by ring]
  norm_num [Real.exp_add, Real.exp_log]

private theorem noHit : meanNoMutation (Real.log 2) (fun k => treeLength (trees k)) = 5 / 16 := by
  change (𝔼 k : Fin 2, Real.exp (-(Real.log 2 * treeLength (trees k)))) = 5 / 16
  norm_num [Fintype.expect_eq_sum_div_card, treeLength, trees, Fin.sum_univ_two, Real.exp_neg,
    Real.exp_log, exp_three_log_two]

-- The plug-in uses mean length two, not the two conditional no-mutation masses.
example : Real.exp (-(Real.log 2 * 𝔼 k, treeLength (trees k))) <
    meanNoMutation (Real.log 2) (fun k => treeLength (trees k)) := by
  rw [noHit]
  have h : Real.exp (Real.log 2 * 2) = 4 := by
    rw [mul_two, Real.exp_add]
    norm_num [Real.exp_log]
  norm_num [Fintype.expect_eq_sum_div_card, treeLength, trees, Fin.sum_univ_two, Real.exp_neg, h]

-- On each tree a first hit is allocated in proportion to branch length. Averaging this
-- allocation gives 23/48; the working singleton cell gives 121/256 instead.
example : (𝔼 k : Fin 2, (1 - Real.exp (-(Real.log 2 * treeLength (trees k)))) *
      (trees k 0 / treeLength (trees k))) >
    cellMass (meanNoMutation (Real.log 2) (fun k => treeLength (trees k))) trees (some 0) := by
  rw [noHit]
  change _ > (1 - 5 / 16) * pooledFraction trees 0
  rw [pooledSingleton]
  norm_num [Fintype.expect_eq_sum_div_card, treeLength, trees, Fin.sum_univ_two, Real.exp_neg,
    Real.exp_log, exp_three_log_two]

example : HasDerivAt (fun μ => cellMass (meanNoMutation μ (fun k => treeLength (trees k)))
    trees (some 0)) (11 / 8) 0 := by
  have ht : 0 < ∑ k : Fin 2, treeLength (trees k) := by
    norm_num [treeLength, trees, Fin.sum_univ_two]
  have h := hasDerivAt_cellMass_zero trees ht 0
  have hm : (𝔼 k : Fin 2, trees k 0) = 11 / 8 := by
    norm_num [trees, Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]
  rwa [← hm]

-- Zero pooled length is not a conditional law; the unconditional no-mutation mass is one.
example (μ : ℝ) : pooledFraction (fun (_ : Fin 2) (_ : Fin 2) => 0) 0 = 0 ∧
    meanNoMutation μ (fun _ : Fin 2 => 0) = 1 := by
  simp [pooledFraction, treeLength, meanNoMutation]

-- Empty observations have unit score, even at the boundary. One observed zero-weight
-- polymorphic bin, without any numerical floor, gives zero instead.
example (q : ℝ) : compositeLikelihood q trees (fun _ => 0) = 1 := by
  simp [compositeLikelihood]

example : compositeLikelihood (1 / 2) (fun _ : Fin 1 => (![1, 0] : Fin 2 → ℝ))
    (fun a => if a = some 1 then 1 else 0) = 0 := by
  norm_num [compositeLikelihood_factorization, pooledFraction, treeLength, Fin.sum_univ_two,
    Fin.prod_univ_two]

-- For two samples of one copy each, only (1,0) and (0,1) are segregating.
private abbrev Joint := {p : Fin 2 × Fin 2 // p ≠ (0, 0) ∧ p ≠ (1, 1)}

example : Fintype.card Joint = 2 := by decide

example : compositeLikelihood (1 / 2) (fun (_ : Fin 1) (_ : Joint) => 1)
    (fun _ => 1) = 1 / 32 := by
  have hc : Fintype.card Joint = 2 := by decide
  norm_num [compositeLikelihood_factorization, pooledFraction, treeLength, hc,
    Finset.prod_const, Finset.sum_const]

open MeasureTheory ProbabilityTheory MathlibExt.Biology.PopulationGenetics.Coalescent in
/-- On a one-point genealogy law with class lengths `t`, the counts of `siteCountLaw` are
independent Poisson with means `μ * t i`. -/
private theorem siteCountLaw_dirac {ι : Type*} [Fintype ι] (t : ι → NNReal) (μ : NNReal)
    (n : ι → ℕ) :
    (siteCountLaw (Measure.dirac ()) (fun _ => t) measurable_const μ).real {n} =
      ∏ j, Real.exp (-((μ : ℝ) * t j)) * ((μ : ℝ) * t j) ^ n j / (n j).factorial := by
  rw [siteCountLaw, Measure.dirac_bind (Kernel.measurable _), branchMutationKernel,
    Kernel.comap_apply, piPoissonKernel_apply, measureReal_def, Measure.pi_singleton,
    ENNReal.toReal_prod]
  simp_rw [← measureReal_def, poissonMeasure_real_singleton, NNReal.coe_mul]

-- On a one-point genealogy, a site carries no mutation with probability `exp (-(μ T))`, and
-- exactly one mutation, on a branch of class `i`, with probability `μ t_i exp (-(μ T))`.
example {ι : Type*} [Fintype ι] (t : ι → NNReal) (μ : NNReal) :
    (siteCountLaw (MeasureTheory.Measure.dirac ()) (fun _ => t) measurable_const μ).real {0} =
      Real.exp (-((μ : ℝ) * ∑ j, (t j : ℝ))) := by
  rw [siteCountLaw_dirac, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  simp

example {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ι → NNReal) (μ : NNReal) (i : ι) :
    (siteCountLaw (MeasureTheory.Measure.dirac ()) (fun _ => t) measurable_const μ).real
        {Pi.single i 1} =
      μ * t i * Real.exp (-((μ : ℝ) * ∑ j, (t j : ℝ))) := by
  have h (j : ι) : Real.exp (-((μ : ℝ) * t j)) * ((μ : ℝ) * t j) ^ (Pi.single i 1 : ι → ℕ) j /
      ((Pi.single i 1 : ι → ℕ) j).factorial =
      (if j = i then (μ : ℝ) * t i else 1) * Real.exp (-((μ : ℝ) * t j)) := by
    by_cases hj : j = i
    · subst hj
      rw [ite_eq_left rfl, Pi.single_eq_same, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      ring
    · simp [hj]
  rw [siteCountLaw_dirac, Finset.prod_congr rfl (fun j _ => h j), Finset.prod_mul_distrib,
    Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ i), Finset.mul_sum, ← Finset.sum_neg_distrib,
    Real.exp_sum]

end DomainsTest.Biology.PopulationGenetics.Coalescent.SFSCompositeLikelihood
