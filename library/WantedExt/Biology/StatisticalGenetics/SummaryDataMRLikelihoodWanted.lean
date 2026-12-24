/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace WantedExt.Biology.StatisticalGenetics.SummaryDataMRLikelihoodWanted

open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization (ivw weightedSSR)

/-- The summary-data Mendelian randomization models in Burgess et al. take `ξ` as the vector of
nuisance variant–exposure associations and `β` as the causal-effect parameter. For `K` variants,
`σX` and `σY` are nonnegative standard errors, `ρ` is a positive semidefinite variant correlation
matrix with diagonal `1`, and `θ ∈ [-1, 1]` is the same-variant exposure–outcome association
correlation when both standard errors are nonzero. The specification gives:

* For uncorrelated variants and disjoint samples, the product of the `2K` real normal laws with
  means `ξ i` and `β * ξ i` and variances `(σX i)^2` and `(σY i)^2`.
* For correlated variants and disjoint samples, the product of the two multivariate normal laws
  with the same means and with covariance entries `σX i * σX j * ρ i j` and
  `σY i * σY j * ρ i j`.
* For overlapping samples, the joint multivariate normal law with those marginal means and
  covariance blocks and the cross block `C i j = θ * σX i * σY j * ρ i j` (and its transpose).
* For observed exposure and outcome summaries `x` and `y`, the ordinary IVW estimate
  `∑ i, x i * y i / (σY i)^2` divided by `∑ i, (x i)^2 / (σY i)^2`. This minimizes the
  weighted residual sum of squares through the origin. Division by zero is zero, so variants
  with `σY i = 0` contribute zero and a zero total weight gives the estimate zero.

The Gaussian laws allow singular covariance matrices; no existence, uniqueness, or accuracy
claim about likelihood maximizers is made.

Source: S. Burgess, R. A. Scott, N. J. Timpson, G. Davey Smith, S. G. Thompson, EPIC-InterAct
Consortium, *Using published data in Mendelian randomization: a blueprint for efficient
identification of causal risk factors*, European Journal of Epidemiology 30 (2015), 543–552,
<https://doi.org/10.1007/s10654-015-0011-z> (PMC4516908). Equations (1)–(5) (not read; unverified). -/
public def_wanted summaryDataMRLikelihood {K : ℕ} (ξ x y : Fin K → ℝ) (β : ℝ)
    (σX σY : Fin K → ℝ≥0)
    (ρ : {R : Matrix (Fin K) (Fin K) ℝ // R.PosSemidef ∧ ∀ i, R i i = 1})
    (θ : Set.Icc (-1 : ℝ) 1) :
    let meanY := fun i => β * ξ i
    let scaledCov (u v : Fin K → ℝ≥0) : Matrix (Fin K) (Fin K) ℝ :=
      fun i j => (u i : ℝ) * (v j : ℝ) * ρ.val i j
    let covX := scaledCov σX σX
    let covY := scaledCov σY σY
    let cross := (θ : ℝ) • scaledCov σX σY
    let seY := fun i => (σY i : ℝ)
    {law : Measure ((Fin K ⊕ Fin K) → ℝ) //
      law = Measure.pi (Sum.elim (fun i => gaussianReal (ξ i) (σX i ^ 2))
        (fun i => gaussianReal (meanY i) (σY i ^ 2)))} ×
    {law : Measure (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K)) //
      law = (multivariateGaussian (WithLp.toLp 2 ξ) covX).prod
        (multivariateGaussian (WithLp.toLp 2 meanY) covY)} ×
    {law : Measure (EuclideanSpace ℝ (Fin K ⊕ Fin K)) //
      law = multivariateGaussian (WithLp.toLp 2 (Sum.elim ξ meanY))
        (Matrix.fromBlocks covX cross cross.transpose covY)} ×
    {estimate : ℝ // estimate = ivw x y seY ∧
      IsMinOn (weightedSSR x y seY) Set.univ estimate}

end WantedExt.Biology.StatisticalGenetics.SummaryDataMRLikelihoodWanted
