/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.AssociationTests.RegionSpecificPooledLIS
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Tests of region-specific pooled LIS -/

open MeasureTheory ProbabilityTheory Finset
open Domains.Biology.StatisticalGenetics.RegionSpecificPooledLIS
open MathlibExt.Probability.Statistics.MultipleTesting
open Cslib.MachineLearning.Sequence.HiddenMarkov
open Cslib.MachineLearning.Sequence

namespace RegionSpecificPooledLISTest

noncomputable section

-- Both states emit a standard normal. The stationary null probability is b.
private def parameters (b : ℝ) (hb : b ∈ Set.Icc (0 : ℝ) 1) : Parameters 1 where
  a := 1 - b
  b := b
  bounds := ⟨⟨sub_nonneg.mpr hb.2, sub_le_self _ hb.1⟩, hb⟩
  switches := by simp
  weight _ := 1
  nonneg _ := zero_le_one
  total := by simp
  mean _ := 0
  variance _ := 1
  regular _ := one_ne_zero

-- One SNP per chromosome, with each chromosome consisting of a single region.
private abbrev study (n : ℕ) : Design (Fin n) n where
  chromosome i := i
  components _ := 1
  last _ := 0
  site := ((Equiv.sigmaEquivProd (Fin n) (Fin 1)).trans (Equiv.prodUnique _ _)).symm

-- A real, continuously distributed observation and a null state of probability one.
example (α : ℝ) (hα : 0 ≤ α) :
    let D := study 1
    let ψ : D.Fit := fun _ ↦ parameters 1 (by simp)
    let Z : ℝ → D.Panel := fun x _ _ ↦ x
    ∫ x, falseDiscoveryProportion (D.nulls 0) (D.rejections ψ (Z x) α) ∂gaussianReal 0 1 ≤ α := by
  intro D ψ Z
  apply D.global_fdr ψ (θ := fun _ ↦ 0) (Z := Z) _ hα
  refine ⟨measurable_const, Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ measurable_id,
    fun f _ _ ↦ ?_⟩
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h₁ := volume_preserving_funUnique (Fin 1) (Fin 1 → ℝ)
  have h₂ := volume_preserving_funUnique (Fin 1) ℝ
  refine Eq.trans (h₂.integral_comp' _).symm ?_
  refine Eq.trans (h₁.integral_comp' _).symm ?_
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  change gaussianPDFReal 0 1 (z 0 0) * f 0 (Z (z 0 0)) = ∑ p, D.density ψ p z * f p z
  have hz : Z (z 0 0) = z := by
    funext i j
    fin_cases i
    change Fin 1 at j
    exact congrArg (z 0) (Subsingleton.elim (0 : Fin 1) j)
  have density (p : D.Paths) : D.density ψ p z =
      if p 0 0 = 0 then gaussianPDFReal 0 1 (z 0 0) else 0 := by
    rw [Design.density, Fintype.prod_unique]
    change (ψ 0).hmm.init (p 0 0) * (ψ 0).hmm.emit (p 0 0) (z 0 0) = _
    by_cases h : p 0 0 = 0 <;> simp [Parameters.hmm, ψ, parameters, h]
  rw [hz, sum_eq_single_of_mem (0 : D.Paths) (mem_univ _) ?_]
  · rw [density, ite_eq_left (show (0 : D.Paths) 0 0 = 0 from rfl)]
  · intro p _ hp
    have h : p 0 0 ≠ 0 := by
      intro e
      apply hp
      funext r i
      fin_cases r
      change Fin 1 at i
      exact (congrArg (fun k : Fin 1 ↦ p 0 k) (Subsingleton.elim i 0)).trans e
    rw [density, ite_eq_right h, zero_mul]

-- At level 1/2, the second SNP would not pass alone. The pooled rule rejects both.
example (z : (study 2).Panel) :
    let ψ : (study 2).Fit := fun i ↦ parameters (if i = 0 then 0 else 1) (by split <;> simp)
    (study 2).rejections ψ z (1 / 2) = univ := by
  intro ψ
  have score (i : Fin 2) : (study 2).pooled ψ z i = if i = 0 then 0 else 1 := by
    have hp := (gaussianPDFReal_pos 0 1 (z i 0) one_ne_zero).ne'
    change (ψ i).lis (T := 0) (z i) 0 = _
    by_cases h : i = 0 <;>
      simp [Parameters.lis, ψ, h, smoothed, forward, backward, likelihood_eq_sum_forward,
        Fin.sum_univ_two, Parameters.hmm, parameters, HiddenMarkovLaw.extend]
    exact hp
  let q := (study 2).pooled ψ z
  have full : firstCalls 2 2 = univ := by decide
  have hk : bayesFDRCount (fun i ↦ 1 - q (Tuple.sort q i)) (1 / 2) = 2 := by
    apply Nat.findGreatest_eq
    rw [posteriorExpectedFDR, full]
    simp only [sub_sub_cancel, Equiv.sum_comp, card_univ, Fintype.card_fin]
    norm_num [Fin.sum_univ_two, q, score]
  change sortedPrefixRejections q (1 / 2) = univ
  rw [sortedPrefixRejections, hk, full, map_univ_equiv]

end

end RegionSpecificPooledLISTest
