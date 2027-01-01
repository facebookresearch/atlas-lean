/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.Kingman
public import Domains.Biology.PopulationGenetics.Coalescent.MutationRateRatio
public import Mathlib.Probability.Distributions.Poisson.Basic

@[expose] public section

namespace WantedExt.Biology.MutationRateRatioWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Coalescent
open scoped NNReal

/-- The per-target moment estimate, a short name for `MutationRateRatio.targetAdjustedEstimate`.
Zero target sizes or a zero reference count give `none`; otherwise the estimate is the known rate
times the ratio of counts per target. -/
noncomputable abbrev rateEstimate (refRate : ℝ≥0) (lRef lNew sRef sNew : ℕ) : Option ℝ≥0 :=
  Domains.Biology.PopulationGenetics.Coalescent.MutationRateRatio.targetAdjustedEstimate
    refRate lRef lNew sRef sNew

/-- Instantiate the existing Kingman mean-count and Watterson results with
`θ = 2 * timeScale * rate * targets`. With `timeScale = 2N`, `rate` is per generation
and `timeScale * K.totalLength` is the tree length in generations. -/
theorem kingman_moments {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) (K : KingmanTimes P n)
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) [SigmaFinite (P.trim hm)]
    (S : Ω → ℝ) (hSi : Integrable S P) (timeScale rate : ℝ≥0) (targets : ℕ)
    (hS : P[S | m] =ᵐ[P] fun ω =>
      (2 * ((timeScale : ℝ) * (rate : ℝ) * targets)) / 2 * K.totalLength ω)
    (hn : 2 ≤ n) :
    P[S] = (rate : ℝ) * targets * ∫ ω, (timeScale : ℝ) * K.totalLength ω ∂P ∧
    P[fun ω => S ω / (harmonic (n - 1) : ℝ)] =
      2 * ((timeScale : ℝ) * (rate : ℝ) * targets) := by
  refine ⟨?_, K.watterson_unbiased hm hSi hS hn⟩
  rw [K.integral_segSites hm hSi hS, integral_const_mul, K.integral_totalLength]
  ring

/-- Mutation-rate ratios from infinite-sites segregating-site counts.
For integrable counts with conditional means `μc * Lc * treec`, equal finite positive
mean tree lengths give `E[Sc] = μc * Lc * E[treec]` and cancel from the ratio of
population means. Rates are per target per unit of the supplied tree lengths;
`kingman_moments` supplies the explicit conversion from generations to Kingman time.
The reference aggregate intensity and both target sizes must be positive; the new
class rate and count may be zero. Independence between classes is unnecessary for
these mean identities, so the statement also covers dependent classes with these
conditional means.

The observed moment equation has the unique estimate
`μ1 * ((S2 / L2) / (S1 / L1))` when `S1 > 0`. Equal positive target sizes recover
the adjacent one-step MNV/SNV site-count rule in Wang et al. A zero reference count
is undefined. The last implication uses the conditional Poisson probability of zero
to show that this event has positive probability. Cancellation concerns population
means: it asserts neither unbiasedness of the observed ratio nor equality between
an expectation of a ratio and a ratio of expectations.

Source: Q. Wang, E. Pierce-Hoffman, B. B. Cummings, J. Alföldi, L. C. Francioli,
L. D. Gauthier et al., "Landscape of multi-nucleotide variants in 125,748 human exomes
and 15,708 genomes", Nature Communications (2020), Methods "Defining one-step MNVs
and MNVs in repetitive context" and "Estimation of the global MNV rate per
substitution pattern", https://doi.org/10.1038/s41467-019-12438-5, PMCID PMC7253413.
Only the equal-target observed count-ratio rule is attributed to this source;
the expectation identities and target-size correction are derived here. -/
theorem_wanted mutation_rate_ratio {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) [SigmaFinite (P.trim hm)]
    (tree₁ tree₂ : Ω → ℝ≥0)
    (hT₁ : Integrable (fun ω => (tree₁ ω : ℝ)) P)
    (hT₂ : Integrable (fun ω => (tree₂ ω : ℝ)) P)
    (hcommon : (∫ ω, (tree₂ ω : ℝ) ∂P) = ∫ ω, (tree₁ ω : ℝ) ∂P)
    (hpositive : 0 < ∫ ω, (tree₁ ω : ℝ) ∂P)
    (μ₁ μ₂ : ℝ≥0) (L₁ L₂ : ℕ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hreference : 0 < (μ₁ : ℝ) * L₁)
    (S₁ S₂ : Ω → ℕ)
    (hS₁i : Integrable (fun ω => (S₁ ω : ℝ)) P)
    (hS₂i : Integrable (fun ω => (S₂ ω : ℝ)) P)
    (hS₁ : P[fun ω => (S₁ ω : ℝ) | m] =ᵐ[P]
      fun ω => (μ₁ : ℝ) * L₁ * (tree₁ ω : ℝ))
    (hS₂ : P[fun ω => (S₂ ω : ℝ) | m] =ᵐ[P]
      fun ω => (μ₂ : ℝ) * L₂ * (tree₂ ω : ℝ)) :
    P[fun ω => (S₁ ω : ℝ)] = (μ₁ : ℝ) * L₁ * ∫ ω, (tree₁ ω : ℝ) ∂P ∧
    P[fun ω => (S₂ ω : ℝ)] = (μ₂ : ℝ) * L₂ * ∫ ω, (tree₂ ω : ℝ) ∂P ∧
    0 < P[fun ω => (S₁ ω : ℝ)] ∧
    P[fun ω => (S₂ ω : ℝ)] / P[fun ω => (S₁ ω : ℝ)] =
      ((μ₂ : ℝ) * L₂) / ((μ₁ : ℝ) * L₁) ∧
    (∀ (s₁ s₂ : ℕ), 0 < s₁ →
      rateEstimate μ₁ L₁ L₂ s₁ s₂ =
        some (μ₁ * ((s₂ / (L₂ : ℝ≥0)) / (s₁ / (L₁ : ℝ≥0))))) ∧
    (∀ (s₁ s₂ : ℕ), 0 < s₁ → ∀ r : ℝ≥0,
      rateEstimate μ₁ L₁ L₂ s₁ s₂ = some r ↔
        (s₂ : ℝ≥0) / s₁ = (r * L₂) / (μ₁ * L₁)) ∧
    (L₁ = L₂ → ∀ s₁ s₂ : ℕ, 0 < s₁ →
      rateEstimate μ₁ L₁ L₂ s₁ s₂ = some (μ₁ * (s₂ / (s₁ : ℝ≥0)))) ∧
    (∀ s₂ : ℕ, rateEstimate μ₁ L₁ L₂ 0 s₂ = none) ∧
    (∀ s₁ : ℕ, 0 < s₁ → rateEstimate μ₁ L₁ L₂ s₁ 0 = some 0) ∧
    ((P[fun ω => if S₁ ω = 0 then (1 : ℝ) else 0 | m] =ᵐ[P]
      fun ω => ((poissonMeasure (μ₁ * L₁ * tree₁ ω)) {0}).toReal) →
      0 < P {ω | S₁ ω = 0})

end WantedExt.Biology.MutationRateRatioWanted
