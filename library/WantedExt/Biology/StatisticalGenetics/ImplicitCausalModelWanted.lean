/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.ImplicitCausalModel

/-!
# Consistency of implicit causal models with a global confounder

For the model of
`Domains.Biology.StatisticalGenetics.ImplicitCausalModel` with a confounder `β` of fixed
dimension shared by all individuals and parameters `ϑ = (β, φ, θ) ∈ ℝᵏ`, under the hypotheses of
the Bernstein–von Mises theorem at the true parameter `ϑ₀`:

* `posterior_concentration`: as the number `N` of individuals tends to infinity, the posterior of
  `ϑ` concentrates at `ϑ₀`, and so does the posterior of every measurable function `g(ϑ)` that is
  continuous at `ϑ₀`, in particular the confounder `β` and the trait parameters `θ`: they
  concentrate at `β₀` and at `θ₀`, the parameters of the true trait mechanism `f_y*`;
* `posterior_predictive_do_converges`: since `p(y | do(x), ϑ) = p(y | x, ϑ)`
  (`individualLaw_apply`), the posterior predictive law of the trait under `do(x)` converges to
  the true interventional law, in the average over the genotype `x` of the individuals.

## References

* D. Tran and D. M. Blei, *Implicit causal models for genome-wide association studies*,
  International Conference on Learning Representations (ICLR) 2018,
  <https://openreview.net/forum?id=SyELrEeAb>; read as the preprint arXiv:1710.10742 (v1, 2017),
  Proposition 1 and Appendix A; the published ICLR text was not checked.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.ImplicitCausalModelWanted

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open Domains.Biology.StatisticalGenetics.ImplicitCausalModel

/-- **Concentration of the posterior** (Proposition 1 of the source for a global confounder of
finite dimension). Let `ϑ₀ ∈ ℝᵏ` be the true parameter of a parametric model `M` that satisfies
the hypotheses of the Bernstein–von Mises theorem (`BvMConditions`) with the prior `π`. Then, as
the number `N` of i.i.d. observations from `P_{ϑ₀}` tends to infinity with `k` fixed, the marginal
likelihood is positive and finite with probability tending to `1`, and for every measurable
function `g` of the parameters that is continuous at `ϑ₀` (with values in a pseudo-metric space),
every `ε > 0` and `δ > 0`, the probability that the posterior mass of
`{ϑ | dist (g ϑ) (g ϑ₀) ≤ ε}` is below `1 - δ` tends to `0`. With `g` the identity this is the
concentration of the posterior at `ϑ₀`; with `g` the projection to the confounder `β` and to the
trait parameters `θ`, the concentration of their posteriors at `β₀` and `θ₀`.

Source: Tran and Blei (2018), Proposition 1 and Appendix A (which invokes the Bernstein–von Mises
theorem); the hypotheses are those of van der Vaart, *Asymptotic Statistics* (1998), Theorem 10.1,
written out in `BvMConditions`, and the concentration follows from the total-variation
conclusion of that theorem. -/
theorem_wanted posterior_concentration {k : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (M : DensityModel k 𝒵) (π : Measure (Param k)) (ϑ₀ : Param k)
    (h : BvMConditions M π ϑ₀) {F : Type*} [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    (g : Param k → F)
    (hg : Measurable g) (hgc : ContinuousAt g ϑ₀) :
    Tendsto (fun N : ℕ => M.sampleLaw ϑ₀ N
      {z | 0 < M.marginalLikelihood π z ∧ M.marginalLikelihood π z < ∞}) atTop (𝓝 1) ∧
    ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun N : ℕ => M.sampleLaw ϑ₀ N
        {z | ¬ (1 - ENNReal.ofReal δ ≤ M.postMass π z (g ⁻¹' Metric.closedBall (g ϑ₀) ε))})
        atTop (𝓝 0)

/-- **Convergence of the posterior predictive law under `do(x)`.** In the implicit causal model
`x = f_x(ε_x, ϑ)`, `y = f_y(ε_y, x, ϑ)` with independent noise variables `ε_x ∼ sx` and
`ε_y ∼ sy` (the law `P_ϑ` of `(x, y)` is `individualLaw`), under the hypotheses of the
Bernstein–von Mises theorem at the true parameter `ϑ₀`, for every measurable set `A` of traits
and every `ε > 0` the probability, under `N` i.i.d. observations from `P_{ϑ₀}`, that the
posterior predictive mass `postPredDo` of `A` under `do(x)` differs from the true interventional
mass `doLaw sy fy ϑ₀ x A` by more than `ε`, on average over `x ∼ marginalX sx fx ϑ₀`, tends to
`0`. Convergence at every `x`, including genotypes outside the support of `x`, is not claimed:
the interventional law at such `x` is not determined by the data.

Source: Tran and Blei (2018), Proposition 1 and Appendix A, read for a global confounder of
finite dimension; the sense of the convergence is made explicit here, and the step from the
concentration of the posterior (`posterior_concentration`) to this statement is derived here:
differentiability in quadratic mean gives the continuity of `ϑ ↦ P_ϑ` in total variation at `ϑ₀`,
`hlaw` and Tonelli's theorem bound the average over `x` of the difference of the interventional
masses by twice the joint total-variation distance (supremum over events). -/
theorem_wanted posterior_predictive_do_converges {k : ℕ} {Ex Ey X Y : Type*}
    [MeasurableSpace Ex] [MeasurableSpace Ey] [MeasurableSpace X] [MeasurableSpace Y]
    (M : DensityModel k (X × Y)) (π : Measure (Param k)) (ϑ₀ : Param k)
    (h : BvMConditions M π ϑ₀) (sx : Measure Ex) (sy : Measure Ey)
    [IsProbabilityMeasure sx] [IsProbabilityMeasure sy] (fx : Ex → Param k → X)
    (fy : Ey → X → Param k → Y)
    (hfx : Measurable fun q : Ex × Param k => fx q.1 q.2)
    (hfy : Measurable fun q : (Ey × X) × Param k => fy q.1.1 q.1.2 q.2)
    (hlaw : ∀ ϑ, M.law ϑ = individualLaw sx sy fx fy ϑ) {A : Set Y} (hA : MeasurableSet A)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => M.sampleLaw ϑ₀ N
      {z | ENNReal.ofReal ε ≤ ∫⁻ x, ENNReal.ofReal
        |(postPredDo M π sy fy z x A).toReal - (doLaw sy fy ϑ₀ x A).toReal|
          ∂(marginalX sx fx ϑ₀)}) atTop (𝓝 0)

end WantedExt.Biology.StatisticalGenetics.ImplicitCausalModelWanted
