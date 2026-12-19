/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Independent sums of multivariate Gaussian vectors

Write $\mathcal N(\mu, S)$ for `multivariateGaussian μ S`, the multivariate Gaussian measure on
`EuclideanSpace ℝ ι` with mean `μ` and covariance matrix `S`. This file proves that a finite sum
of independent random vectors with such laws, for positive semidefinite covariance matrices,
again has such a law.

## Main results

* `ProbabilityTheory.map_sum_multivariateGaussian_of_iIndepFun`: a finite sum of independent
  almost everywhere measurable random vectors with laws $\mathcal N(m_k, S_k)$, for positive
  semidefinite $S_k$, has law $\mathcal N(\sum_k m_k, \sum_k S_k)$.

The proof compares characteristic functions.

## References

* J. J. Berg and G. Coop, "A Population Genetic Signal of Polygenic Adaptation",
  *PLoS Genetics* 10 (2014), e1004412, the paragraph containing Equation (3).
-/

public section

open MeasureTheory Matrix WithLp Complex
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Sums of independent multivariate Gaussian vectors.** Write $\mathcal N(m, S)$ for the
multivariate Gaussian measure on $\mathbb R^\iota$ with mean $m$ and covariance matrix $S$. Let
$(X_k)_{k \in \kappa}$ be a finite family of almost everywhere measurable random vectors in
$\mathbb R^\iota$ that are independent under a measure $P$ (independence makes $P$ a probability
measure), and suppose that $X_k$ has law $\mathcal N(m_k, S_k)$ with $S_k$ positive
semidefinite for every $k$. Then
$\sum_k X_k$ has law $\mathcal N\left(\sum_k m_k, \sum_k S_k\right)$.

Source: J. J. Berg and G. Coop, "A Population Genetic Signal of Polygenic Adaptation",
*PLoS Genetics* 10 (2014), e1004412, the paragraph containing Equation (3). -/
theorem map_sum_multivariateGaussian_of_iIndepFun {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype κ] {X : κ → Ω → EuclideanSpace ℝ ι}
    (hX : ∀ k, AEMeasurable (X k) P) (hind : iIndepFun X P) {m : κ → EuclideanSpace ℝ ι}
    {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).PosSemidef)
    (hlaw : ∀ k, P.map (X k) = multivariateGaussian (m k) (S k)) :
    P.map (fun ω => ∑ k, X k ω) = multivariateGaussian (∑ k, m k) (∑ k, S k) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hsum : (∑ k, S k).PosSemidef := posSemidef_sum _ fun k _ => hS k
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [hind.charFun_map_fun_sum_eq_prod hX, Finset.prod_apply]
  simp_rw [hlaw, charFun_multivariateGaussian (hS _), charFun_multivariateGaussian hsum]
  rw [← Complex.exp_sum]
  congr 1
  simp only [inner_sum, sum_mulVec, dotProduct_sum]
  push_cast
  rw [Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_div]

end ProbabilityTheory
