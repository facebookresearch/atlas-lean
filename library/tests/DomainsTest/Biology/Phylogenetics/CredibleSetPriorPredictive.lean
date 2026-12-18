/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.CredibleSetPriorPredictive

/-!
# Tests for credible-set coverage under the prior predictive

These tests specialize
`WantedExt.Biology.CredibleSetPriorPredictiveWanted.credibleSet_priorPredictive_coverage`
to independent fair Boolean parameters and data, with the proper credible set `{true}`.
They check complementary coverage, a positive replicate-count mass, and both quantile
minimality characterizations.

The private fixtures
`DomainsTest.Biology.Phylogenetics.CredibleSetPriorPredictive.fairPrior` and
`DomainsTest.Biology.Phylogenetics.CredibleSetPriorPredictive.fairKernel` define the model.
`DomainsTest.Biology.Phylogenetics.CredibleSetPriorPredictive.posteriorVersion`,
`DomainsTest.Biology.Phylogenetics.CredibleSetPriorPredictive.credible`, and
`DomainsTest.Biology.Phylogenetics.CredibleSetPriorPredictive.eventMeasurable`
verify the posterior agreement, credibility, and event measurability.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open WantedExt.Biology.CredibleSetPriorPredictiveWanted

namespace DomainsTest.Biology.Phylogenetics.CredibleSetPriorPredictive

private noncomputable def fairPrior : Measure Bool :=
  bernoulliMeasure true false (⟨1 / 2, by norm_num⟩ : unitInterval)

private instance : IsProbabilityMeasure fairPrior := by
  unfold fairPrior
  infer_instance

private noncomputable def fairKernel : Kernel Bool Bool := Kernel.const Bool fairPrior

private instance : IsMarkovKernel fairKernel := by
  unfold fairKernel
  infer_instance

private lemma posteriorVersion : fairKernel =ᵐ[fairKernel ∘ₘ fairPrior]
    fairKernel†fairPrior := by
  apply ae_eq_posterior_of_compProd_eq
  simp only [fairKernel, Measure.const_comp, measure_univ, one_smul,
    Measure.compProd_const, Measure.prod_swap]

private lemma credible : ∀ d : Bool, fairKernel d ({true} : Set Bool) =
    ENNReal.ofReal ((⟨1 / 2, by norm_num⟩ : unitInterval) : ℝ) := by
  intro d
  norm_num [fairKernel, fairPrior, bernoulliMeasure_apply]
  exact ENNReal.coe_nnreal_eq _

private lemma eventMeasurable : MeasurableSet {z : Bool × Bool | z.1 ∈ ({true} : Set Bool)} :=
  MeasurableSet.of_discrete

example : (fairPrior ⊗ₘ fairKernel) {z : Bool × Bool | z.1 ≠ true} = (1 / 2 : ℝ≥0∞) := by
  have h := (credibleSet_priorPredictive_coverage.{0, 0, 0} fairPrior fairKernel fairKernel
    posteriorVersion ⟨1 / 2, by norm_num⟩ (by norm_num) (by norm_num)
    (fun _ => {true}) eventMeasurable credible).1
  have hc : {z : Bool × Bool | z.1 ≠ true} = {z : Bool × Bool | z.1 ∈ ({true} : Set Bool)}ᶜ := by
    ext z
    simp
  rw [hc, measure_compl eventMeasurable (measure_ne_top _ _), h]
  norm_num [ENNReal.ofReal_div_of_pos]

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin 3 → Ω → Bool × Bool) (hIndep : iIndepFun X P)
    (hLaw : ∀ i, HasLaw (X i) (fairPrior ⊗ₘ fairKernel) P) :
    P {ω | coverageCount (fun _ : Bool => ({true} : Set Bool)) X ω = 2} = (3 / 8 : ℝ≥0∞) := by
  have h := (credibleSet_priorPredictive_coverage fairPrior fairKernel fairKernel
    posteriorVersion ⟨1 / 2, by norm_num⟩ (by norm_num) (by norm_num)
    (fun _ => {true}) eventMeasurable credible).2.1 3 Ω P X hIndep hLaw
  rw [h.measure_eq (measurableSet_singleton 2)]
  change (binomial 3 (⟨1 / 2, by norm_num⟩ : unitInterval)) {2} = (3 / 8 : ℝ≥0∞)
  rw [binomial_singleton]
  norm_num [ENNReal.ofReal_div_of_pos]

example :
    (let B := binomial 100 (⟨19 / 20, by norm_num⟩ : unitInterval)
     (∀ k : ℕ, (1 / 40 : ℝ≥0∞) ≤ B (Set.Iic k) ↔ 90 ≤ k) ∧
       (∀ k : ℕ, (39 / 40 : ℝ≥0∞) ≤ B (Set.Iic k) ↔ 99 ≤ k)) := by
  have h := (credibleSet_priorPredictive_coverage.{0, 0, 0} fairPrior fairKernel fairKernel
    posteriorVersion ⟨1 / 2, by norm_num⟩ (by norm_num) (by norm_num)
    (fun _ => {true}) eventMeasurable credible).2.2
  dsimp only at h ⊢
  rcases h with ⟨h89, h90, h98, h99⟩
  constructor
  · intro k
    constructor
    · intro hk
      by_contra hn
      have hle : k ≤ 89 := by omega
      exact (not_lt_of_ge hk)
        ((measure_mono (Set.Iic_subset_Iic.mpr hle)).trans_lt h89)
    · intro hk
      exact h90.trans (measure_mono (Set.Iic_subset_Iic.mpr hk))
  · intro k
    constructor
    · intro hk
      by_contra hn
      have hle : k ≤ 98 := by omega
      exact (not_lt_of_ge hk)
        ((measure_mono (Set.Iic_subset_Iic.mpr hle)).trans_lt h98)
    · intro hk
      exact h99.trans (measure_mono (Set.Iic_subset_Iic.mpr hk))

end DomainsTest.Biology.Phylogenetics.CredibleSetPriorPredictive
