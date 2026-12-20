/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BinomialGLMInteraction
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.NormNum

/-!
# Checks for the binomial GLM interaction test

One tumour, two genes in two samples, four reads per cell of which three are variant reads. On a
fair coin the latent count `3` (heads) or `1` (tails) has mean `2 = 4 σ(0)` and variance
`1 = 4 σ(0) (1 - σ(0))`, so the quasi-binomial model holds with zero effects and dispersion `1`,
and the observed reads are its realization at heads. The test therefore applies to this panel,
and its guarantees give the dimensions for two genes and two samples.
-/

public section

open MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.RegionalHeterogeneity
open MathlibExt.Probability.Statistics.MultipleTesting
open WantedExt.Biology.BinomialGLMInteractionWanted

namespace BinomialGLMInteractionChecks

private def cell : ReadCount := ⟨4, 3, by decide, by decide⟩

private def panel : Panel 2 2 where
  read _ _ := cell
  two_samples := le_rfl
  signal _ := ⟨0, by decide⟩

/-- The fair coin. -/
private noncomputable def coin : Measure Bool := (2⁻¹ : ENNReal) • Measure.count

private instance : IsProbabilityMeasure coin where
  measure_univ := by
    rw [coin, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_bool, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- The latent count: `3` at heads, `1` at tails. -/
private def latent : Fin 1 → Fin 2 → Fin 2 → Bool → ℝ := fun _ _ _ ω => if ω then 3 else 1

private theorem integral_coin (f : Bool → ℝ) : ∫ ω, f ω ∂coin = (f true + f false) / 2 := by
  rw [coin, integral_smul_measure, integral_count, Fintype.sum_bool]
  simp [ENNReal.toReal_inv]
  ring

private theorem model (t : Fin 1) : OverdispersedBinomial coin panel (latent t) 0 0 0 1 := by
  refine ⟨le_rfl, fun i j => ⟨Measurable.of_discrete, MemLp.of_discrete, ?_, ?_⟩⟩
  · rw [integral_coin]
    norm_num [latent, panel, cell, successProbability, Real.sigmoid_zero]
  · rw [variance_eq_sub MemLp.of_discrete, integral_coin, integral_coin]
    norm_num [latent, panel, cell, successProbability, Real.sigmoid_zero]

/-- The test on this one-tumour panel, at corrected significance level `1 / 20`. -/
private noncomputable def result :=
  binomialGLMInteractionTest coin true 1 (fun _ => 2) (fun _ => 2) (fun _ => le_rfl) one_pos
    (fun _ => panel) latent (fun _ => 0) (fun _ => 0) (fun _ => 0) 1 (1 / 20)
    (by norm_num) model (fun _ => ⟨by simp, fun _ => by simp, fun _ => by simp⟩)
    (fun _ _ _ => by norm_num [latent, panel, cell])

-- Three identifiable main effects and one identifiable interaction, positive gene-specific
-- degrees of freedom, a p-value in `[0, 1]`, and the null of vanishing interactions holds here.
example : Module.finrank ℝ (mainEffectSpace 2 2) = 3 ∧
    Module.finrank ℝ ((Fin 2 → Fin 2 → ℝ) ⧸ mainEffectSpace 2 2) = 1 ∧
    (∀ k, 0 < geneDegreesOfFreedom 2 2 k) ∧ (result.1 0).pValue ∈ Set.Icc 0 1 ∧
    0 ≤ (result.1 0).statistic ∧ (result.1 0).nullHypothesis := by
  obtain ⟨-, hmain, hquot, -, hnull, -, -, hstat, hgene, -, hp, -⟩ := result.2 0
  exact ⟨hmain, hquot, fun k => (hgene k).2.2.1, hp, hstat, hnull.mpr fun _ _ => rfl⟩

-- A tumour is called heterogeneous exactly at the BH cutoff of its family of one.
example : (result.1 0).heterogeneous ↔
    (result.1 0).pValue ≤ 1 / 20 * stepUpIndex (fun k => 1 / 20 * k / 1)
      (fun u => (result.1 u).pValue) / 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := result.2 0
  simpa using h

end BinomialGLMInteractionChecks
