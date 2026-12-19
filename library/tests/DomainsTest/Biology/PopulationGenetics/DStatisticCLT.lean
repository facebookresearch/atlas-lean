/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.DStatisticCLT

/-!
# Tests for the D-statistic central limit theorem

Computational checks of the per-site functions on interior allele frequencies,
and corollaries of `dStatistic_central_limit`: the numerator sums have mean zero,
the D-statistic is bounded by one in absolute value, the limiting mean denominator
is unique, and the i.i.d. specialization determines that value.

Source: S. Soraggi, C. Wiuf and A. Albrechtsen, "Powerful Inference with the
D-Statistic on Low-Coverage Whole-Genome Data", G3: Genes, Genomes, Genetics (2018),
Appendix 1, Theorem 1, equation (8), conditions (9)–(11), and Theorem 5,
https://doi.org/10.1534/g3.117.300192.
-/

namespace DomainsTest.Biology.PopulationGenetics.DStatisticCLT

open MeasureTheory ProbabilityTheory Filter
open MathlibExt.Biology.PopulationGenetics.FStatistics
open WantedExt.Biology.DStatisticCLTWanted
open scoped Topology

example : siteX ![0.1, 0.4, 0.7, 0.2] = -0.15 := by
  norm_num [siteX]

example : siteY ![0.1, 0.4, 0.7, 0.2] = 0.2604 := by
  norm_num [siteY]

example : treeWeight 0 = ![1, 0, 1, 0, 1, 0] := rfl

example : edgeDepth 4 = 3 := rfl

example : dStatistic (fun (i : ℕ) (_ : Unit) => (i : ℝ)) (fun (_ : ℕ) (_ : Unit) => 1) 3 () = 1 := by
  norm_num [dStatistic, Finset.sum_range_succ]

/-- Measurability of the per-site numerator function. -/
private theorem siteX_meas_test : Measurable siteX := by
  unfold siteX
  exact ((measurable_pi_apply 0).sub (measurable_pi_apply 1)).mul
    ((measurable_pi_apply 2).sub (measurable_pi_apply 3))

/-- The numerator sums have mean zero: the mean-zero and boundedness parts give
integrability and a vanishing sum of expectations. -/
private theorem integral_sum_siteX_eq_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (models : ℕ → DriftModel μ (Fin 6) (Fin 4)) (ℱ : ℕ → Filtration ℕ mΩ)
    (hweights : ∀ i, (models i).weight = treeWeight)
    (hmartingale : ∀ i p, Martingale (lineageFrequency (models i) p) (ℱ i) μ)
    (hmeas : ∀ i p, Measurable ((models i).freq p))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : iIndepFun (fun i ω p => (models i).freq p ω) μ) (M : ℕ) :
    ∫ ω, ∑ i ∈ Finset.range M, siteX (fun p => (models i).freq p ω) ∂μ = 0 := by
  have hmain := dStatistic_central_limit μ models ℱ hweights hmartingale hmeas hfreq hind
  have hmean : ∀ i, ∫ ω, siteX (fun p => (models i).freq p ω) ∂μ = 0 := hmain.1
  have hbound : ∀ i, ∀ᵐ ω ∂μ, ‖siteX (fun p => (models i).freq p ω)‖ ≤ 1 := fun i =>
    (hmain.2.1 i).mono fun ω hω => by
      rw [Real.norm_eq_abs]
      exact hω.1
  have hmeasX : ∀ i, Measurable (fun ω => siteX (fun p => (models i).freq p ω)) := fun i =>
    siteX_meas_test.comp (measurable_pi_iff.mpr (hmeas i))
  rw [integral_finsetSum _ (fun i _ =>
    Integrable.of_bound (hmeasX i).aestronglyMeasurable 1 (hbound i))]
  simp [hmean]

/-- The D-statistic is bounded by one in absolute value almost surely. -/
private theorem abs_dStatistic_le_one {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (models : ℕ → DriftModel μ (Fin 6) (Fin 4)) (ℱ : ℕ → Filtration ℕ mΩ)
    (hweights : ∀ i, (models i).weight = treeWeight)
    (hmartingale : ∀ i p, Martingale (lineageFrequency (models i) p) (ℱ i) μ)
    (hmeas : ∀ i p, Measurable ((models i).freq p))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : iIndepFun (fun i ω p => (models i).freq p ω) μ) (M : ℕ) :
    ∀ᵐ ω ∂μ, |dStatistic (fun i ω => siteX (fun p => (models i).freq p ω))
      (fun i ω => siteY (fun p => (models i).freq p ω)) M ω| ≤ 1 := by
  have hmain := dStatistic_central_limit μ models ℱ hweights hmartingale hmeas hfreq hind
  have hD : ∀ M, ∀ᵐ ω ∂μ, dStatistic (fun i ω => siteX (fun p => (models i).freq p ω))
      (fun i ω => siteY (fun p => (models i).freq p ω)) M ω ∈ Set.Icc (-1 : ℝ) 1 :=
    hmain.2.2.1
  filter_upwards [hD M] with ω hω
  exact abs_le.mpr (Set.mem_Icc.mp hω)

/-- The limiting mean denominator in `CLTConditions` is unique. -/
private theorem CLTConditions_gamma_unique {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {γ₁ γ₂ : ℝ}
    (h1 : CLTConditions μ X Y γ₁) (h2 : CLTConditions μ X Y γ₂) : γ₁ = γ₂ :=
  tendsto_nhds_unique h1.2.2.1 h2.2.2.1

/-- Under i.i.d. sites, the limiting mean denominator is the single-site mean. -/
private theorem iid_gamma_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (models : ℕ → DriftModel μ (Fin 6) (Fin 4)) (ℱ : ℕ → Filtration ℕ mΩ)
    (hweights : ∀ i, (models i).weight = treeWeight)
    (hmartingale : ∀ i p, Martingale (lineageFrequency (models i) p) (ℱ i) μ)
    (hmeas : ∀ i p, Measurable ((models i).freq p))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : iIndepFun (fun i ω p => (models i).freq p ω) μ)
    (hid : ∀ i, IdentDistrib
      (fun ω => (siteX (fun p => (models i).freq p ω), siteY (fun p => (models i).freq p ω)))
      (fun ω => (siteX (fun p => (models 0).freq p ω), siteY (fun p => (models 0).freq p ω)))
      μ μ)
    (hVar : 0 < variance (fun ω => siteX (fun p => (models 0).freq p ω)) μ)
    {γ : ℝ}
    (hcond : CLTConditions μ (fun i ω => siteX (fun p => (models i).freq p ω))
      (fun i ω => siteY (fun p => (models i).freq p ω)) γ) :
    (∫ ω, siteY (fun p => (models 0).freq p ω) ∂μ) = γ := by
  have hmain := dStatistic_central_limit μ models ℱ hweights hmartingale hmeas hfreq hind
  have hiid := hmain.2.2.2.2 hid hVar
  exact CLTConditions_gamma_unique hiid.1 hcond

/-- The normal limit follows from the general implication applied to the
i.i.d. conditions. -/
private theorem normalLimit_of_iid {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (models : ℕ → DriftModel μ (Fin 6) (Fin 4)) (ℱ : ℕ → Filtration ℕ mΩ)
    (hweights : ∀ i, (models i).weight = treeWeight)
    (hmartingale : ∀ i p, Martingale (lineageFrequency (models i) p) (ℱ i) μ)
    (hmeas : ∀ i p, Measurable ((models i).freq p))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : iIndepFun (fun i ω p => (models i).freq p ω) μ)
    (hid : ∀ i, IdentDistrib
      (fun ω => (siteX (fun p => (models i).freq p ω), siteY (fun p => (models i).freq p ω)))
      (fun ω => (siteX (fun p => (models 0).freq p ω), siteY (fun p => (models 0).freq p ω)))
      μ μ)
    (hVar : 0 < variance (fun ω => siteX (fun p => (models 0).freq p ω)) μ) :
    StandardNormalLimit μ (fun i ω => siteX (fun p => (models i).freq p ω))
      (fun i ω => siteY (fun p => (models i).freq p ω))
      (∫ ω, siteY (fun p => (models 0).freq p ω) ∂μ) := by
  have hmain := dStatistic_central_limit μ models ℱ hweights hmartingale hmeas hfreq hind
  exact hmain.2.2.2.1 _ (hmain.2.2.2.2 hid hVar).1

end DomainsTest.Biology.PopulationGenetics.DStatisticCLT
