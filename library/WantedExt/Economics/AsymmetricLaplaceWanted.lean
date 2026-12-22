/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathlibExt.Economics.AsymmetricLaplaceWanted

noncomputable def laplaceDensity (m α β x : ℝ) : ℝ :=
  α * β / (α + β) *
    if m ≤ x then Real.exp (-α * (x - m)) else Real.exp (-β * (m - x))

def asymmetricRates (α β : ℝ) : Prop := α ≠ β

noncomputable def alLaw (m a σ : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (laplaceDensity m
    ((Real.sqrt (a ^ 2 + 2 * σ ^ 2) - a) / σ ^ 2)
    ((Real.sqrt (a ^ 2 + 2 * σ ^ 2) + a) / σ ^ 2) x)

def distributionData (m α β : ℝ) : Type :=
  { laws : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ //
    (laws.1 : Measure ℝ) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (laplaceDensity m α β x)) ∧
    (laws.1 : Measure ℝ) = alLaw m (1 / α - 1 / β) (Real.sqrt (2 / (α * β))) ∧
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Y : Ω → ℝ),
      (HasLaw Y (laws.2 : Measure ℝ) P ↔
        (∀ᵐ ω ∂P, 0 < Y ω) ∧
          HasLaw (fun ω ↦ Real.log (Y ω)) (laws.1 : Measure ℝ) P) ∧
      (HasLaw Y (laws.2 : Measure ℝ) P →
        (∀ y : ℝ, Real.exp m ≤ y →
          P.real {ω | y < Y ω} = β / (α + β) * (y / Real.exp m) ^ (-α)) ∧
        (∀ y : ℝ, 0 < y → y ≤ Real.exp m →
          P.real {ω | Y ω < y} = α / (α + β) * (y / Real.exp m) ^ β)) }

noncomputable def positiveGeometricMeasure (p : unitInterval) : Measure ℕ :=
  (geometricMeasure p).map Nat.succ

def geometricData (p : unitInterval) : Type :=
  { μ : ProbabilityMeasure ℕ //
    (μ : Measure ℕ) = positiveGeometricMeasure p ∧
    (μ : Measure ℕ).real {0} = 0 ∧
    (∀ n : ℕ, 1 ≤ n →
      (μ : Measure ℕ).real {n} = (1 - (p : ℝ)) ^ (n - 1) * (p : ℝ)) ∧
    Integrable (fun n : ℕ ↦ (n : ℝ)) (μ : Measure ℕ) ∧
    (∫ n : ℕ, (n : ℝ) ∂(μ : Measure ℕ)) = 1 / (p : ℝ) }

/-- **Asymmetric Laplace and double Pareto distributions.**
For real $m$ and positive rates $\alpha,\beta$, let $c=\alpha\beta/(\alpha+\beta)$.
The Laplace law has density $c\exp(-\alpha(x-m))$ for $x\ge m$ and
$c\exp(-\beta(m-x))$ for $x<m$. Equal rates are allowed; unequal rates give the
asymmetric case. The same law is $\mathrm{AL}(m,a,\sigma)$ for
$a=1/\alpha-1/\beta$ and $\sigma=\sqrt{2/(\alpha\beta)}$.

A real random variable $Y$ has the double Pareto law if and only if $Y>0$
almost surely and $\log Y$ has this Laplace law. With junction $M=\exp m$, the
strict upper tail at $y\ge M$ is $\frac{\beta}{\alpha+\beta}(y/M)^{-\alpha}$;
the strict lower tail at $0<y\le M$ is $\frac{\alpha}{\alpha+\beta}(y/M)^\beta$.

For each $0<p<1$, the auxiliary geometric law is supported on the positive
integers. Its mass at $n\ge1$ is $(1-p)^{n-1}p$, and its mean is $1/p$.

Source: A. A. Toda, “Incomplete market dynamics and cross-sectional distributions”,
*Journal of Economic Theory* 154 (2014), 310–348, https://doi.org/10.1016/j.jet.2014.09.015.
In the author's version of 4 February 2015, see §5.1, (5.1)–(5.4), and the
Appendix proof of Theorem 5.1 for the geometric law. Equation (5.1) calls $M$
the mode; here it is the junction, including when $0<\beta<1$. -/
def_wanted asymmetricLaplace_doublePareto_distributions
    (m α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    distributionData m α β ×
      ((p : unitInterval) → 0 < (p : ℝ) → (p : ℝ) < 1 → geometricData p)

end MathlibExt.Economics.AsymmetricLaplaceWanted
