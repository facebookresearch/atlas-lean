/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Support
public import MathlibExt.Probability.ConvexSubGaussianComparison
public import MathlibExt.Probability.MartingaleTransportPlans

/-! # Weak limits of martingale transport plans -/

open MeasureTheory Filter
open scoped BoundedContinuousFunction Topology
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted (IsCoupling)
open MathlibExt.Probability.ConvexSubGaussianComparison (ConvexDominated)
open WantedExt.Probability.MartingaleTransportPlans (martingaleTransportPlans)

namespace WantedExt.Probability.WeakLimitsOfMartingaleTransportPlans

/-- **Weak limits of martingale transport plans.** Let $\mu,\nu$ be probability measures on
$\mathbb R$ with finite first moments. Write $\Pi_M(\mu,\nu)$ for the couplings of $\mu,\nu$
for which $\mathbb E[Y\mid X]=X$ almost surely, where $X,Y$ are the coordinate maps.

1. A coupling $\pi$ belongs to $\Pi_M(\mu,\nu)$ if and only if
   $\int \Delta(x)(y-x)\,d\pi(x,y)=0$ for every bounded continuous $\Delta : \mathbb R\to\mathbb R$.
2. The set $\Pi_M(\mu,\nu)$ is weakly compact. Suppose finitely supported probability measures
   $\mu_n$ converge weakly to $\mu$ and satisfy $\mu_n\preceq_C\nu$ for each $n$: every convex
   real function integrable for both laws has integral under $\mu_n$ at most that under $\nu$.
   Then $\Pi_M(\mu,\nu)\cup\bigcup_n\Pi_M(\mu_n,\nu)$ is weakly compact, and every sequence
   $\pi_n\in\Pi_M(\mu_n,\nu)$ has a subsequence converging weakly to a member of $\Pi_M(\mu,\nu)$.

Sources:
- [M. Beiglböck, P. Henry-Labordère and F. Penkner, "Model-independent bounds for option prices:
  a mass transport approach", *Finance and Stochastics* 17(3):477–501, 2013, read from the copy
  that the first author links for this article on his publication page (file BHLP_05_21.pdf):
  Lemma 2.3 and Proposition 2.4][beiglboeck2013bounds] (weak compactness of $\Pi_M(\mu, \nu)$).
- [M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale
  constraints", *The Annals of Probability* 44(1):42–106, 2016:
  proof of Theorem 2.6][beiglboeck2016transport]
  (compactness of $\Pi_M(\mu, \nu) \cup \bigcup_n \Pi_M(\mu_n, \nu)$ for $\mu_n \to \mu$ weakly
  with $\mu_n \preceq_C \nu$). -/
public theorem_wanted weakLimitsOfMartingaleTransportPlans (μ ν : ProbabilityMeasure ℝ)
    (hμ : Integrable id (μ : Measure ℝ)) (hν : Integrable id (ν : Measure ℝ)) :
    let plans (ρ : ProbabilityMeasure ℝ) (hρ : Integrable id (ρ : Measure ℝ)) :=
      {π : ProbabilityMeasure (ℝ × ℝ) | (π : Measure (ℝ × ℝ)) ∈
        (martingaleTransportPlans ρ ν hρ hν).val}
    (∀ π : ProbabilityMeasure (ℝ × ℝ), IsCoupling μ ν π →
      (π ∈ plans μ hμ ↔ ∀ Δ : ℝ →ᵇ ℝ, (∫ p, Δ p.1 * (p.2 - p.1) ∂(π : Measure (ℝ × ℝ))) = 0)) ∧
    IsCompact (plans μ hμ) ∧
    ∀ (μs : ℕ → ProbabilityMeasure ℝ) (hfin : ∀ n, (μs n : Measure ℝ).support.Finite),
      Tendsto μs atTop (𝓝 μ) → (∀ n, ConvexDominated (μs n) id ν id) →
      have hint (n : ℕ) : Integrable id (μs n : Measure ℝ) := by
        have h := continuousOn_id.integrableOn_compact (μ := (μs n : Measure ℝ)) (hfin n).isCompact
        rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem] at h
        · exact h
        · exact Measure.support_mem_ae
      let P (n : ℕ) := plans (μs n) (hint n)
      IsCompact (plans μ hμ ∪ ⋃ n, P n) ∧
        ∀ π : ℕ → ProbabilityMeasure (ℝ × ℝ), (∀ n, π n ∈ P n) →
          ∃ π₀ ∈ plans μ hμ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (π ∘ φ) atTop (𝓝 π₀)

end WantedExt.Probability.WeakLimitsOfMartingaleTransportPlans
