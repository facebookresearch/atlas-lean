/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.Superspreading
public import Domains.Biology.Omics.MicrobiomeCountModel

/-!
# Negative binomial law of microbiome counts

In the gamma–Poisson model of microbiome counts (`Domains.Biology.Omics.MicrobiomeCountModel`) the
number `K` of reads of a taxon in a sample is Poisson with mean `s Λ`, where `s > 0` is the size
factor of the sample and the rate `Λ` has the gamma law with shape `1 / φ` and scale `φ μ`, or is
`μ` when `φ = 0`.

## Main results

* `countLaw_real_singleton`: for `φ > 0` the probabilities of `K` are the negative binomial
  probabilities `nbPmf (s μ) (1 / φ)`.
* `negBinomial_microbiomeCounts`: the law, the mean and the variance of `K` and of the proportion
  `K / s`, and the behaviour of the variance of `K / s` as `s` varies.

## References

* P. J. McMurdie and S. Holmes, *Waste not, want not: why rarefying microbiome data is
  inadmissible*, PLoS Computational Biology **10** (2014), e1003531, Introduction, Equation (1),
  https://doi.org/10.1371/journal.pcbi.1003531.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Biology.Epidemiology.Superspreading

namespace Domains.Biology.Omics.MicrobiomeCountModel

/-- **Probabilities of a microbiome count.** For size factor `s ≥ 0`, mean relative abundance
`μ > 0` and dispersion `φ > 0`, the count takes the value `k` with the negative binomial probability
`nbPmf (s * μ) φ⁻¹ k` of mean `s μ` and size `1 / φ`.

Source: P. J. McMurdie and S. Holmes, *Waste not, want not: why rarefying microbiome data is
inadmissible*, PLoS Computational Biology **10** (2014), e1003531, Introduction, Equation (1),
https://doi.org/10.1371/journal.pcbi.1003531. -/
theorem countLaw_real_singleton {s μ φ : ℝ} (hs : 0 ≤ s) (hμ : 0 < μ) (hφ : 0 < φ) (k : ℕ) :
    (countLaw s μ φ).real {k} = nbPmf (s * μ) φ⁻¹ k := by
  rw [countLaw_eq_negBinomialMeasure hs hμ hφ,
    negBinomialMeasure_real_singleton (inv_pos.2 hφ) (mul_nonneg hs hμ.le),
    nbPmf_eq_negBinomialReal]

/-- **Negative binomial model of microbiome counts.** Let `μ > 0` be the mean relative abundance of
a taxon and `φ ≥ 0` its dispersion. For a sample of size factor `s > 0` let `K` have the law
`countLaw s μ φ`: `K` is Poisson with mean `s Λ`, where `Λ` has the gamma law with shape `1 / φ` and
scale `φ μ`, or is `μ` if `φ = 0`. Then:

* `K` has a probability law. If `φ > 0`, it is negative binomial with mean `s μ` and size `1 / φ`,
  that is, `K = k` has probability `nbPmf (s * μ) φ⁻¹ k`. If `φ = 0`, it is the Poisson law with
  mean `s μ`.
* `K` has mean `s μ` and variance `s μ + φ s² μ²`.
* The proportion `K / s` has mean `μ` and variance `μ / s + φ μ²`.
* The variance of `K / s` depends on `s`: it is strictly decreasing in `s > 0`. As `s → ∞` it tends
  to `φ μ²`, so it does not tend to `0` if `φ > 0`.

Source: P. J. McMurdie and S. Holmes, *Waste not, want not: why rarefying microbiome data is
inadmissible*, PLoS Computational Biology **10** (2014), e1003531, Introduction, Equation (1) and
the variance formula after it, and Results (overdispersion survey),
https://doi.org/10.1371/journal.pcbi.1003531. -/
theorem negBinomial_microbiomeCounts {μ φ : ℝ} (hμ : 0 < μ) (hφ : 0 ≤ φ) :
    (∀ s : ℝ, 0 < s →
      IsProbabilityMeasure (countLaw s μ φ) ∧
      (0 < φ → ∀ k : ℕ, (countLaw s μ φ).real {k} = nbPmf (s * μ) φ⁻¹ k) ∧
      (φ = 0 → countLaw s μ φ = poissonMeasure (s * μ).toNNReal) ∧
      ∫ k, (k : ℝ) ∂countLaw s μ φ = s * μ ∧
      Var[fun k : ℕ => (k : ℝ); countLaw s μ φ] = s * μ + φ * s ^ 2 * μ ^ 2 ∧
      ∫ k, (k : ℝ) / s ∂countLaw s μ φ = μ ∧
      Var[fun k : ℕ => (k : ℝ) / s; countLaw s μ φ] = μ / s + φ * μ ^ 2) ∧
    StrictAntiOn (fun s => Var[fun k : ℕ => (k : ℝ) / s; countLaw s μ φ]) (Set.Ioi 0) ∧
    Tendsto (fun s => Var[fun k : ℕ => (k : ℝ) / s; countLaw s μ φ]) atTop (𝓝 (φ * μ ^ 2)) ∧
    (0 < φ → ¬Tendsto (fun s => Var[fun k : ℕ => (k : ℝ) / s; countLaw s μ φ]) atTop (𝓝 0)) := by
  refine ⟨fun s hs => ⟨isProbabilityMeasure_countLaw s hμ hφ,
    fun h k => countLaw_real_singleton hs.le hμ h k, ?_, integral_countLaw hs.le hμ hφ,
    variance_countLaw hs.le hμ hφ, integral_proportion hs hμ hφ, variance_proportion hs hμ hφ⟩,
    variance_proportion_strictAntiOn hμ hφ, tendsto_variance_proportion_atTop hμ hφ,
    not_tendsto_variance_proportion_zero hμ⟩
  rintro rfl
  exact countLaw_zero_dispersion s μ

end Domains.Biology.Omics.MicrobiomeCountModel
