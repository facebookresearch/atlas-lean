/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.LiabilityThresholdCorrelationWanted

open MeasureTheory ProbabilityTheory Set

/-- **Attenuation of correlation under a bivariate liability threshold model.** For fixed real
thresholds `z₁` and `z₂`, the liabilities have the centered bivariate normal law with unit
marginal variances and correlation `ρ ∈ [-1, 1]`, including the singular laws at `ρ = ±1`.
The first and second events are strict exceedances of the corresponding thresholds. Their
marginal probabilities `p₁`, `p₂` are the standard normal upper-tail probabilities at the two
thresholds. The observed correlation `r` of the two indicators is the joint exceedance
probability minus `p₁ p₂`, divided by `√(p₁ (1 - p₁) p₂ (1 - p₂))`.

Then `|r ρ| ≤ |ρ|`. Equality occurs exactly at `ρ = 0`, at `ρ = 1` if `z₁ = z₂`, and at
`ρ = -1` if `z₂ = -z₁`. At the matching positive endpoint the indicators agree almost surely;
at the matching negative endpoint they are almost surely complements. In particular there is
strict attenuation for `0 < |ρ| < 1` and for identical liabilities at different thresholds.

For fixed thresholds, `r` is continuous and strictly increasing on `[-1, 1]`. Every observed
correlation in `[r (-1), r 1]` has a unique inverse on `[-1, 1]`. For an observed interval `[a,b]`,
put `lo = max a (r (-1))` and `hi = min b (r 1)`. The liability correlations whose observed values
are in `[a,b]` form the empty set if `hi < lo`; otherwise they form the closed interval from
`inv lo` to `inv hi`, where `inv` is the inverse on the attainable observed range. This specifies
the inverse used for bisection; it is not a numerical error guarantee for Monte Carlo evaluation.

Sources: P.-R. Loh, G. Bhatia, A. Gusev et al., “Contrasting genetic architectures of schizophrenia
and other complex diseases using fast variance-components analysis”, *Nature Genetics* 47
(2015), 1385–1392, Online Methods, “Estimating genetic correlations and total correlations of
disease liabilities”, https://doi.org/10.1038/ng.3431, for attenuation and the recovery procedure.
S. H. Lee, N. R. Wray, M. E. Goddard and P. M. Visscher, “Estimating missing heritability for
disease from genome-wide association studies”, *American Journal of Human Genetics* 88 (2011),
294–305, “Liability Threshold Model”, https://doi.org/10.1016/j.ajhg.2011.02.002, for the
threshold convention. The source does not prove the complete equality classification, the
continuous, strictly monotone inverse on the closed attainable range, or the exact endpoint
formula with its empty-intersection case. -/
public theorem_wanted liability_threshold_correlation (z₁ z₂ : ℝ) :
    let law := fun ρ : ℝ => multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
      (fun i j => if i = j then 1 else ρ)
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {x | z₁ < x 0}
    let B : Set (EuclideanSpace ℝ (Fin 2)) := {x | z₂ < x 1}
    let p₁ := (gaussianReal 0 1).real (Ioi z₁)
    let p₂ := (gaussianReal 0 1).real (Ioi z₂)
    let r := fun ρ => ((law ρ).real (A ∩ B) - p₁ * p₂) /
      Real.sqrt (p₁ * (1 - p₁) * p₂ * (1 - p₂))
    let L := Icc (-1 : ℝ) 1
    let P := Icc (r (-1)) (r 1)
    (∀ ρ ∈ L, |r ρ| ≤ |ρ| ∧
      (|r ρ| = |ρ| ↔ ρ = 0 ∨ (ρ = 1 ∧ z₁ = z₂) ∨ (ρ = -1 ∧ z₂ = -z₁))) ∧
    (z₁ = z₂ → ∀ᵐ x ∂law 1, x ∈ B ↔ x ∈ A) ∧
    (z₂ = -z₁ → ∀ᵐ x ∂law (-1), x ∈ B ↔ x ∉ A) ∧
    ContinuousOn r L ∧ StrictMonoOn r L ∧
    ∃ inv : P ≃ L, (∀ y : P, r (inv y : ℝ) = (y : ℝ)) ∧
      ∀ a b : ℝ,
        let lo := max a (r (-1))
        let hi := min b (r 1)
        L ∩ r ⁻¹' Icc a b =
          if h : lo ≤ hi then
            Icc (inv ⟨lo, le_max_right _ _, h.trans (min_le_right _ _)⟩ : ℝ)
              (inv ⟨hi, (le_max_right _ _).trans h, min_le_right _ _⟩ : ℝ)
          else ∅

end WantedExt.Biology.StatisticalGenetics.LiabilityThresholdCorrelationWanted
